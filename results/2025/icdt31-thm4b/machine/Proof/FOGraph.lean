import Proof.FOTime
import Proof.Unit

/-!
# The unit-step graph on tuples of a token structure

A vertex of the unit-step graph at a timestamp is represented by a tuple of elements: a label
code, `A` object slots (positions whose runs of bits are the objects), and `kT` digits of the
timestamp.
-/

namespace Proof

open Problem FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Proof.FO

/-! ### Values of runs of bits -/

/-- The number with the given bits, least significant first. -/
def bval : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bval l

theorem bval_bits (n : ℕ) : bval n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bval]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h; simp [bval]
    · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all), bval, ih, Nat.bit_val]
      omega

/-! ### Labels -/

/-- The label of a vertex: its kind, without its objects. -/
inductive Lab
  | node (C : RelSym)
  | tr (k j i : ℕ) (m : Bool)
  deriving DecidableEq

/-- The label of a vertex. -/
def Vx.lab : Vx → Lab
  | .node C _ => .node C
  | .tr k j i _ m => .tr k j i m

/-- The IDB relations of a program. -/
def idbList (π : Program) : List RelSym := (π.map (·.head.rel)).dedup

/-- The body atom `j` of the rule `k`. -/
def bodyAt (π : Program) (k j : ℕ) : Option TAtom := (π[k]?).bind (·.body[j]?)

/-- The transit labels of a program. -/
def trLabs (π : Program) : List Lab :=
  (List.range π.length).flatMap fun k => (π[k]?).toList.flatMap fun r =>
    (List.range r.body.length).flatMap fun j => (r.body[j]?).toList.flatMap fun b =>
      (List.range (b.ops.length + 1)).flatMap fun i => [Lab.tr k j i false, Lab.tr k j i true]

/-- All labels of a program. -/
def labList (π : Program) : List Lab := (idbList π).map Lab.node ++ trLabs π

/-- The code of a label. -/
def code (π : Program) (l : Lab) : ℕ := (labList π).idxOf l

/-- The number of objects of a label. -/
def objCount (π : Program) : Lab → ℕ
  | .node C => C.arity
  | .tr k j _ _ => ((bodyAt π k j).map (·.atom.args.length)).getD 0

theorem code_lt {π : Program} {l : Lab} (h : l ∈ labList π) : code π l < (labList π).length :=
  List.idxOf_lt_length_of_mem h

theorem getElem_code {π : Program} {l : Lab} (h : l ∈ labList π) :
    (labList π)[code π l]? = some l := by
  rw [code, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h)]
  simp [List.getElem_idxOf]

theorem code_inj {π : Program} {l l' : Lab} (h : l ∈ labList π) (h' : l' ∈ labList π)
    (he : code π l = code π l') : l = l' := by
  have := getElem_code h
  rw [he, getElem_code h'] at this
  exact (Option.some.inj this).symm

theorem mem_labList_node {π : Program} {r : Rule} (hr : r ∈ π) :
    Lab.node r.head.rel ∈ labList π := by
  simp only [labList, idbList, List.mem_append, List.mem_map, List.mem_dedup]
  exact .inl ⟨_, ⟨r, hr, rfl⟩, rfl⟩

theorem mem_labList_node' {π : Program} {C : RelSym} (h : IsIDB π C) : Lab.node C ∈ labList π := by
  obtain ⟨r, hr, rfl⟩ := h; exact mem_labList_node hr

theorem mem_labList_tr {π : Program} {k j i : ℕ} {r : Rule} {b : TAtom} (hr : π[k]? = some r)
    (hb : r.body[j]? = some b) (hi : i ≤ b.ops.length) (m : Bool) :
    Lab.tr k j i m ∈ labList π := by
  simp only [labList, trLabs, List.mem_append, List.mem_flatMap, List.mem_range,
    Option.mem_toList]
  refine .inr ⟨k, (List.getElem?_eq_some_iff.1 hr).1, r, hr, j, (List.getElem?_eq_some_iff.1 hb).1,
    b, hb, i, by omega, by cases m <;> simp⟩

/-! ### The layout of the tuples -/

variable (A kT : ℕ)

/-- The width of the tuples. -/
abbrev wid : ℕ := 1 + A + kT

/-- The label slot. -/
def iLab : Fin (wid A kT) := ⟨0, by unfold wid; omega⟩

/-- The object slot `t` (slot `0` beyond `A`). -/
def iObj (t : ℕ) : Fin (wid A kT) :=
  if h : t < A then ⟨1 + t, by unfold wid; omega⟩ else ⟨0, by unfold wid; omega⟩

/-- The timestamp digit `d`. -/
def iTim (d : Fin kT) : Fin (wid A kT) := ⟨1 + A + d, by unfold wid; omega⟩

variable {A kT}

/-- The objects of a tuple: the values of the runs at its first `n` object slots. -/
noncomputable def objVals (w : List Tok) {M : Ordered.Structure tokLang} (x : Fin (wid A kT) → M)
    (n : ℕ) : List ℕ :=
  (List.range n).map fun t => bval (runAt w (x (iObj A kT t)).val)

/-- The timestamp of a tuple. -/
noncomputable def timeOf (i : Instance) {M : Ordered.Structure tokLang}
    (x : Fin (wid A kT) → M) : ℤ :=
  i.db.start - (M.size ^ (kT - 1) : ℕ) + (lexRank (fun d => x (iTim A kT d)) : ℕ)

/-- The vertex represented by a tuple. -/
noncomputable def decV (π : Program) (i : Instance) {M : Ordered.Structure tokLang}
    (x : Fin (wid A kT) → M) : Vx × ℤ :=
  match (labList π)[(x (iLab A kT)).val]? with
  | some (.node C) => (.node C (objVals (toks i) x C.arity), timeOf i x)
  | some (.tr k j ii m) =>
      (.tr k j ii (objVals (toks i) x (objCount π (.tr k j ii m))) m, timeOf i x)
  | none => (.node ⟨0, 0⟩ [], timeOf i x)

end Proof
