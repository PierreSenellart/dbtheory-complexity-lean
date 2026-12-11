import Proof.Reach

/-!
# The automata of the reduction, at the level of Lean

The constructed instance has, over a transition system `A` with a linear order,

* letters `(sym k b, x)` (block kind `k`, variable `x`, value `b`), and two markers
  `start` and `stop`;
* the query automaton `Q`, accepting `start · Γ* · stop`;
* the format automaton `F`, accepting `start · u · stop` when `u` is not a sequence of
  blocks of kinds `0 1* 2`;
* for each clause `c` of the group of kind `g`, the automaton `C g` (on `c`), accepting when
  some block of kind `g` falsifies `c`;
* for each kind `g` and element `z`, the automaton `L g` (on `z`), accepting when a block of
  kind `g` and the next block are not linked at `z`.

Each automaton has finitely many state tags `St`, and a state is a tag together with an
element of `A` (its *coordinate*). The transition function `δ` reads the tags and a finite
vector `Cd` of first-order conditions on the coordinates of the state and of the letter.
-/

namespace Thm1

open FirstOrder Language Structure DescriptiveComplexity

/-! ### Tags -/

/-- Letter tags. -/
inductive LTag
  | start
  | stop
  | sym (k : Fin 3) (b : Bool)
  deriving DecidableEq, Fintype

/-- Automaton families. -/
inductive Fam
  | Q
  | F
  | C (g : Fin 3)
  | L (g : Fin 3)
  deriving DecidableEq, Fintype

/-- State tags. -/
inductive St
  | q0
  | q1
  | q2
  | f0
  | fI
  | fK (k : Fin 3)
  | fErr
  | fFin
  | c0 (g : Fin 3)
  | cN (g : Fin 3)
  | cY (g : Fin 3)
  | cAcc (g : Fin 3)
  | cFin (g : Fin 3)
  | l0 (g : Fin 3)
  | lM (g : Fin 3) (c r : Option Bool)
  | lAcc (g : Fin 3)
  | lFin (g : Fin 3)
  deriving DecidableEq, Fintype

/-- The conditions on the coordinates `s` (of the state) and `a` (of the letter) read by a
transition. -/
@[ext] structure Cd where
  /-- `a` is the least element. -/
  aMin : Bool
  /-- `a` is the greatest element. -/
  aMax : Bool
  /-- `s` is the greatest element. -/
  sMax : Bool
  /-- `a` is the successor of `s`. -/
  succ : Bool
  /-- `a = s`. -/
  eq : Bool
  /-- `a` occurs positively in the clause `s`. -/
  pos : Bool
  /-- `a` occurs negatively in the clause `s`. -/
  neg : Bool
  /-- `a` is a state variable. -/
  sv : Bool
  /-- `s` is the next-state copy of `a`. -/
  nxt : Bool
  deriving DecidableEq

instance : Finite Cd :=
  Finite.of_injective
    (fun c : Cd => (c.aMin, c.aMax, c.sMax, c.succ, c.eq, c.pos, c.neg, c.sv, c.nxt))
    (fun c d h => by cases c; cases d; simp only [Prod.mk.injEq] at h; simp [h])

/-- The coordinate of the target state: that of the source state, or that of the letter. -/
inductive Sel
  | same
  | letter
  deriving DecidableEq

/-- The family of a state tag. -/
def St.fam : St → Fam
  | .q0 | .q1 | .q2 => .Q
  | .f0 | .fI | .fK _ | .fErr | .fFin => .F
  | .c0 g | .cN g | .cY g | .cAcc g | .cFin g => .C g
  | .l0 g | .lM g _ _ | .lAcc g | .lFin g => .L g

/-- The initial state tag of a family. -/
def Fam.init : Fam → St
  | .Q => .q0
  | .F => .f0
  | .C g => .c0 g
  | .L g => .l0 g

/-- Final state tags. -/
def St.final : St → Bool
  | .q2 | .fFin | .cFin _ | .lFin _ => true
  | _ => false

/-- The block kinds allowed to follow each other. -/
def Allowed (k k' : Fin 3) : Prop := (k = 0 ∨ k = 1) ∧ (k' = 1 ∨ k' = 2)

instance (k k' : Fin 3) : Decidable (Allowed k k') := by unfold Allowed; infer_instance

/-- The format automaton accepts the letter: inside a block, the next variable of the same
kind; at the end of a block, the first variable of an allowed kind. -/
def FmtOK (k k' : Fin 3) (c : Cd) : Prop :=
  (c.sMax = false ∧ k' = k ∧ c.succ = true) ∨ (c.sMax = true ∧ c.aMin = true ∧ Allowed k k')

instance (k k' : Fin 3) (c : Cd) : Decidable (FmtOK k k' c) := by unfold FmtOK; infer_instance

/-- One step of the clause automaton inside the blocks: `cur` says whether the clause is
already satisfied in the current block. -/
def clStep (g : Fin 3) (cur : Bool) (k : Fin 3) (b : Bool) (c : Cd) : St :=
  if k = g then
    (if c.aMax = true then
      (if (cur || (c.pos && b) || (c.neg && !b)) = true then .cN g else .cAcc g)
    else
      (if (cur || (c.pos && b) || (c.neg && !b)) = true then .cY g else .cN g))
  else .cN g

/-- The link condition, read from the conditions. -/
def lkCond (g : Fin 3) (c : Cd) : Prop :=
  (g = 0 ∧ c.eq = true ∧ c.sv = true) ∨ (g = 1 ∧ c.sv = true ∧ c.nxt = true)

instance (g : Fin 3) (c : Cd) : Decidable (lkCond g c) := by unfold lkCond; infer_instance

/-- One step of the link automaton: `cr` is the value carried from the previous block (if it
was of kind `g`), `r` the value recorded in the current block. -/
def lkStep (g : Fin 3) (cr r : Option Bool) (k : Fin 3) (b : Bool) (c : Cd) : St :=
  if lkCond g c ∧ cr ≠ none ∧ cr ≠ some b then .lAcc g
  else
    (if c.aMax = true then .lM g (if k = g ∧ c.eq = true then some b else r) none
    else .lM g cr (if k = g ∧ c.eq = true then some b else r))

/-- **The transition function.** -/
def δ : St → LTag → Cd → Option (St × Sel)
  | .q0, .start, _ => some (.q1, .same)
  | .q1, .sym _ _, _ => some (.q1, .same)
  | .q1, .stop, _ => some (.q2, .same)
  | .f0, .start, _ => some (.fI, .same)
  | .fI, .sym k _, c => if k = 0 ∧ c.aMin = true then some (.fK 0, .letter) else some (.fErr, .same)
  | .fK k, .sym k' _, c => if FmtOK k k' c then some (.fK k', .letter) else some (.fErr, .same)
  | .fErr, .sym _ _, _ => some (.fErr, .same)
  | .fI, .stop, _ => some (.fFin, .same)
  | .fK k, .stop, c => if k = 2 ∧ c.sMax = true then none else some (.fFin, .same)
  | .fErr, .stop, _ => some (.fFin, .same)
  | .c0 g, .start, _ => some (.cN g, .same)
  | .cN g, .sym k b, c => some (clStep g false k b c, .same)
  | .cY g, .sym k b, c => some (clStep g true k b c, .same)
  | .cAcc g, .sym _ _, _ => some (.cAcc g, .same)
  | .cAcc g, .stop, _ => some (.cFin g, .same)
  | .l0 g, .start, _ => some (.lM g none none, .same)
  | .lM g cr r, .sym k b, c => some (lkStep g cr r k b c, .same)
  | .lAcc g, .sym _ _, _ => some (.lAcc g, .same)
  | .lAcc g, .stop, _ => some (.lFin g, .same)
  | _, _, _ => none

/-! ### Static properties of `δ` -/

theorem clStep_cases (g : Fin 3) (cur : Bool) (k : Fin 3) (b : Bool) (c : Cd) :
    clStep g cur k b c = .cN g ∨ clStep g cur k b c = .cY g ∨ clStep g cur k b c = .cAcc g := by
  unfold clStep; split_ifs <;> simp

theorem lkStep_cases (g : Fin 3) (cr r : Option Bool) (k : Fin 3) (b : Bool) (c : Cd) :
    (∃ cr' r', lkStep g cr r k b c = .lM g cr' r') ∨ lkStep g cr r k b c = .lAcc g := by
  unfold lkStep; split_ifs <;> simp

theorem clStep_fam (g : Fin 3) (cur : Bool) (k : Fin 3) (b : Bool) (c : Cd) :
    (clStep g cur k b c).fam = .C g := by
  rcases clStep_cases g cur k b c with h | h | h <;> rw [h] <;> rfl

theorem lkStep_fam (g : Fin 3) (cr r : Option Bool) (k : Fin 3) (b : Bool) (c : Cd) :
    (lkStep g cr r k b c).fam = .L g := by
  rcases lkStep_cases g cr r k b c with ⟨_, _, h⟩ | h <;> rw [h] <;> rfl

/-- Shape of every transition: the possible (source, letter, target) tag triples, grouped. -/
theorem δ_some {σ σ' : St} {ℓ : LTag} {c : Cd} {sel : Sel} (h : δ σ ℓ c = some (σ', sel)) :
    σ'.fam = σ.fam ∧ σ' ≠ σ'.fam.init ∧ (σ'.final = true ↔ ℓ = .stop) ∧ σ.final = false ∧
      (ℓ = .start ↔ σ = σ.fam.init) := by
  cases σ <;> cases ℓ <;> simp only [δ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (try split_ifs at h) <;> (try simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h) <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> (try simp [St.fam, Fam.init, St.final])
  all_goals first
    | (rcases clStep_cases .. with h | h | h <;> rw [h] <;> simp [St.fam, Fam.init, St.final])
    | (rcases lkStep_cases .. with ⟨_, _, h⟩ | h <;> rw [h] <;> simp [St.fam, Fam.init, St.final])

theorem δ_init_letter {f : Fam} {ℓ : LTag} {c : Cd} {x : St × Sel} (h : δ f.init ℓ c = some x) :
    ℓ = .start := by
  obtain ⟨σ', sel⟩ := x
  have := (δ_some h).2.2.2.2
  cases f <;> simp_all [Fam.init, St.fam]

theorem init_final (f : Fam) : f.init.final = false := by cases f <;> rfl

theorem init_fam (f : Fam) : f.init.fam = f := by cases f <;> rfl

end Thm1
