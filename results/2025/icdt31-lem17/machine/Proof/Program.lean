import Proof.Datalog

/-!
# The datalog program of the reduction

Following the proof of Lemma 17, the program has a goal predicate `G` and a "finger" that slides
along a `Next`-chain of objects until it finds an error in the encoded computation. Here an object
of the chain stands for a whole configuration (a block): it carries one label `Lab(n, b)` for
every bit name `n` of the block, with value `b`. The finger is split into the IDB predicates
`H 0, …, H L` (where `L` is the number of bit names), which check, one bit name at a time, that
the object carries a label for each bit before moving to the next object along `Next`.

A block holds the code `u` of a configuration (`W` bits), a binary counter (`W` bits), and the
variables of a CNF `cls` (a Cook–Levin tableau) that certifies one step (or none) from the code of
this block to the code of the next block. The errors are local patterns over an object and its
`Next`-successor: two labels for the same bit, a falsified clause, a certificate variable that
disagrees with a code, a wrong counter increment, and a counter overflow not followed by the
accepting code (all ones). The goal is derived when the first block is not the initial one, or
when the finger is derived on it.
-/

namespace Proof

open Problem

/-! ### Names -/

/-- The binary relation `Next`. -/
def pNext : ℕ := Nat.pair 0 0
/-- The goal predicate `G`. -/
def pGoal : ℕ := Nat.pair 1 0
/-- The unary relation `Stop`, an explicit end marker. -/
def pStop : ℕ := Nat.pair 2 0
/-- The finger predicates `H j`. -/
def pH (j : ℕ) : ℕ := Nat.pair 3 j
/-- The label `Lab(n, b)`: bit `n` has value `b`. -/
def pLab (n : ℕ) (b : Bool) : ℕ := Nat.pair 4 (Nat.pair n b.toNat)

/-- Bit names: code bits, counter bits, and tableau variables. -/
def nCode (j : ℕ) : ℕ := Nat.pair 0 j
def nCnt (j : ℕ) : ℕ := Nat.pair 1 j
def nTab (i : ℕ) : ℕ := Nat.pair 2 i
/-- The index of the `j`-th certificate variable of a Cook–Levin tableau. -/
def certIdx (j : ℕ) : ℕ := Nat.pair 1 j

/-! ### Patterns -/

/-- A literal of a pattern: a variable (`0` for `X`, `1` for `Y`), a bit name and a value. -/
abbrev Lit := ℕ × ℕ × Bool

def labAtom (l : Lit) : Atom := ⟨pLab l.2.1 l.2.2, [l.1]⟩

/-- The rule deriving `H 0 (X)` from a pattern over `X` and its successor `Y`. -/
def patRule (pat : List Lit) : Rule := ⟨⟨pH 0, [0]⟩, ⟨pNext, [0, 1]⟩ :: pat.map labAtom⟩

/-- The bit names of a block. -/
def bitList (W : ℕ) (cls : List (List (ℕ × Bool))) : List ℕ :=
  (List.range W).map nCode ++ (List.range W).map nCnt ++
    (List.range (2 * W)).map (fun j => nTab (certIdx j)) ++
    cls.flatMap (fun cl => cl.map (fun l => nTab l.1))

def dupPats (bl : List ℕ) : List (List Lit) := bl.map fun n => [(0, n, false), (0, n, true)]

def clausePats (cls : List (List (ℕ × Bool))) : List (List Lit) :=
  cls.map fun cl => cl.map fun l => (0, nTab l.1, !l.2)

def linkPats (W : ℕ) : List (List Lit) :=
  (List.range W).flatMap fun j => [false, true].flatMap fun b =>
    [[(0, nTab (certIdx j), b), (0, nCode j, !b)],
      [(0, nTab (certIdx (W + j)), b), (1, nCode j, !b)]]

def cntPatsA (W : ℕ) : List (List Lit) :=
  (List.range W).flatMap fun i => (List.range i).flatMap fun j => [false, true].map fun b =>
    [(0, nCnt j, false), (0, nCnt i, b), (1, nCnt i, !b)]

def cntPatsB (W : ℕ) : List (List Lit) :=
  (List.range W).flatMap fun i => [false, true].map fun b =>
    (List.range i).map (fun j => ((0 : ℕ), nCnt j, true)) ++ [(0, nCnt i, b), (1, nCnt i, b)]

def ovfPats (W : ℕ) : List (List Lit) :=
  (List.range W).map fun j =>
    (List.range W).map (fun i => ((0 : ℕ), nCnt i, true)) ++ [(1, nCode j, false)]

def allPats (W : ℕ) (cls : List (List (ℕ × Bool))) : List (List Lit) :=
  dupPats (bitList W cls) ++ clausePats cls ++ linkPats W ++ cntPatsA W ++ cntPatsB W ++ ovfPats W

/-! ### Rules -/

def chainRule (n j : ℕ) (b : Bool) : Rule :=
  ⟨⟨pH j, [0]⟩, [⟨pLab n b, [0]⟩, ⟨pH (j + 1), [0]⟩]⟩

def chainRules (bl : List ℕ) : List Rule :=
  bl.zipIdx.flatMap fun p => [false, true].map fun b => chainRule p.1 p.2 b

def stepRule (L : ℕ) : Rule := ⟨⟨pH L, [0]⟩, [⟨pNext, [0, 1]⟩, ⟨pH 0, [1]⟩]⟩

def stopRule : Rule := ⟨⟨pH 0, [0]⟩, [⟨pStop, [0]⟩]⟩

def goalRule : Rule := ⟨⟨pGoal, [0]⟩, [⟨pH 0, [0]⟩]⟩

def initRule (n : ℕ) (b : Bool) : Rule := ⟨⟨pGoal, [0]⟩, [⟨pLab n b, [0]⟩]⟩

def initRules (W : ℕ) (init : List Bool) : List Rule :=
  (List.range W).map (fun j => initRule (nCode j) (!init.getD j false)) ++
    (List.range W).map (fun j => initRule (nCnt j) true)

/-- **The program.** -/
def prog (W : ℕ) (init : List Bool) (cls : List (List (ℕ × Bool))) : List Rule :=
  chainRules (bitList W cls) ++ stepRule (bitList W cls).length :: stopRule :: goalRule ::
    (initRules W init ++ (allPats W cls).map patRule)

/-- **The instance** `(π, G)`. -/
def inst (W : ℕ) (init : List Bool) (cls : List (List (ℕ × Bool))) : Instance :=
  ⟨prog W init cls, pGoal⟩

/-! ### Basic facts -/

section Basic

variable {W : ℕ} {init : List Bool} {cls : List (List (ℕ × Bool))}

@[simp] theorem pH_inj {i j : ℕ} : pH i = pH j ↔ i = j := by simp [pH, Nat.pair_eq_pair]
@[simp] theorem pLab_inj {n n' : ℕ} {b b' : Bool} : pLab n b = pLab n' b' ↔ n = n' ∧ b = b' := by
  simp only [pLab, Nat.pair_eq_pair, true_and]
  cases b <;> cases b' <;> simp
@[simp] theorem pH_ne_pNext (j : ℕ) : pH j ≠ pNext := by simp [pH, pNext, Nat.pair_eq_pair]
@[simp] theorem pH_ne_pGoal (j : ℕ) : pH j ≠ pGoal := by simp [pH, pGoal, Nat.pair_eq_pair]
@[simp] theorem pH_ne_pStop (j : ℕ) : pH j ≠ pStop := by simp [pH, pStop, Nat.pair_eq_pair]
@[simp] theorem pH_ne_pLab (j n : ℕ) (b : Bool) : pH j ≠ pLab n b := by
  simp [pH, pLab, Nat.pair_eq_pair]
@[simp] theorem pGoal_ne_pNext : pGoal ≠ pNext := by simp [pGoal, pNext, Nat.pair_eq_pair]
@[simp] theorem pGoal_ne_pStop : pGoal ≠ pStop := by simp [pGoal, pStop, Nat.pair_eq_pair]
@[simp] theorem pGoal_ne_pLab (n : ℕ) (b : Bool) : pGoal ≠ pLab n b := by
  simp [pGoal, pLab, Nat.pair_eq_pair]
@[simp] theorem pLab_ne_pNext (n : ℕ) (b : Bool) : pLab n b ≠ pNext := by
  simp [pLab, pNext, Nat.pair_eq_pair]
@[simp] theorem pStop_ne_pNext : pStop ≠ pNext := by simp [pStop, pNext, Nat.pair_eq_pair]
@[simp] theorem pLab_ne_pStop (n : ℕ) (b : Bool) : pLab n b ≠ pStop := by
  simp [pLab, pStop, Nat.pair_eq_pair]

@[simp] theorem nCode_inj {i j : ℕ} : nCode i = nCode j ↔ i = j := by simp [nCode]
@[simp] theorem nCnt_inj {i j : ℕ} : nCnt i = nCnt j ↔ i = j := by simp [nCnt]
@[simp] theorem nTab_inj {i j : ℕ} : nTab i = nTab j ↔ i = j := by simp [nTab]
@[simp] theorem nCode_ne_nCnt (i j : ℕ) : nCode i ≠ nCnt j := by simp [nCode, nCnt]
@[simp] theorem nCnt_ne_nCode (i j : ℕ) : nCnt i ≠ nCode j := by simp [nCode, nCnt]
@[simp] theorem nCode_ne_nTab (i j : ℕ) : nCode i ≠ nTab j := by simp [nCode, nTab]
@[simp] theorem nTab_ne_nCode (i j : ℕ) : nTab i ≠ nCode j := by simp [nCode, nTab]
@[simp] theorem nCnt_ne_nTab (i j : ℕ) : nCnt i ≠ nTab j := by simp [nCnt, nTab]
@[simp] theorem nTab_ne_nCnt (i j : ℕ) : nTab i ≠ nCnt j := by simp [nCnt, nTab]

/-- The variables of patterns are `0` and `1`. -/
theorem lit_var_of_mem_allPats {pat : List Lit} (hpat : pat ∈ allPats W cls) :
    ∀ l ∈ pat, l.1 = 0 ∨ l.1 = 1 := by
  simp only [allPats, dupPats, clausePats, linkPats, cntPatsA, cntPatsB, ovfPats, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil] at hpat
  rcases hpat with (((((⟨n, -, rfl⟩ | ⟨cl, -, rfl⟩) | ⟨j, -, b, -, h⟩) | ⟨i, -, j, -, b, -, rfl⟩) |
    ⟨i, -, b, -, rfl⟩) | ⟨j, -, rfl⟩)
  · simp
  · intro l hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
    simp
  · rcases h with rfl | rfl | h <;> simp_all
  · simp
  · intro l hl
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil] at hl
    rcases hl with ⟨_, _, rfl⟩ | rfl | rfl | h <;> simp_all
  · intro l hl
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil] at hl
    rcases hl with ⟨_, _, rfl⟩ | rfl | h <;> simp_all

/-- **Classification of the rules.** -/
theorem mem_prog {r : Rule} : r ∈ prog W init cls ↔
    (∃ j, ∃ h : j < (bitList W cls).length, ∃ b, r = chainRule (bitList W cls)[j] j b) ∨
    r = stepRule (bitList W cls).length ∨ r = stopRule ∨ r = goalRule ∨
    (∃ n b, r = initRule n b) ∧ r ∈ initRules W init ∨
    (∃ pat ∈ allPats W cls, r = patRule pat) := by
  simp only [prog, List.mem_append, List.mem_cons, chainRules, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ((⟨⟨n, j⟩, hp, b, -, rfl⟩ | rfl | rfl | rfl | h | ⟨pat, hpat, rfl⟩))
    · rw [List.mem_zipIdx_iff_getElem?] at hp
      obtain ⟨hj, hn⟩ := List.getElem?_eq_some_iff.1 hp
      exact Or.inl ⟨j, hj, b, by simp [hn]⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h⟩))))
      simp only [initRules, List.mem_append, List.mem_map] at h
      rcases h with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> exact ⟨_, _, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pat, hpat, rfl⟩))))
  · rintro (⟨j, hj, b, rfl⟩ | rfl | rfl | rfl | ⟨-, h⟩ | ⟨pat, hpat, rfl⟩)
    · refine Or.inl ⟨((bitList W cls)[j], j), ?_, b, by simp, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hj]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pat, hpat, rfl⟩))))

end Basic

end Proof
