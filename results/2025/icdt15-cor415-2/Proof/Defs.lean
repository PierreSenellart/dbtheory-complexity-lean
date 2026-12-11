import Spec
import DescriptiveComplexity.Problems.SatUnsat.Hardness

/-!
# The instance built from a pair of CNF formulas

From a SAT-UNSAT instance `A` (two CNF formulas, the *sides* `false` and `true`), with a
linear order, we build an instance `(q, {e⁺}, {e⁻}, q)` of ⪯^cod-specialization-verification:

* `q` is a Boolean CQ, the conjunction of a chain gadget for each clause of each side: the
  variable `v_x` holds the truth value of `x`, `z_c` is `0`, and `s_{c,x}` is the
  disjunction of the literals of `c` on the variables `≤ x`;
* `e⁺` interprets the relations of side `false` by the Boolean gadget and those of side
  `true` by the all-zero instance; `e⁻` the other way round.

Then `q → e⁺` iff the first formula is satisfiable and `q → e⁻` iff the second one is, and
`q` is a ⪯^cod-specialization for `(q, E)` iff `q` fits `E`.
-/

set_option linter.unusedSectionVars false

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Spec

/-! ## The two sides of a SAT-UNSAT instance -/

/-- The clause symbol of a side. -/
def clSym (s : Bool) : Language.satPair.Relations 1 := if s then spIsCl₂ else spIsCl₁
/-- The positive-occurrence symbol of a side. -/
def posSym (s : Bool) : Language.satPair.Relations 2 := if s then spPos₂ else spPos₁
/-- The negative-occurrence symbol of a side. -/
def negSym (s : Bool) : Language.satPair.Relations 2 := if s then spNeg₂ else spNeg₁

section Sides
variable {A : Type} [Language.satPair.Structure A]

/-- `c` is a clause of side `s`. -/
def IsCl (s : Bool) (c : A) : Prop := RelMap (clSym s) ![c]
/-- `x` occurs positively in the clause `c` of side `s`. -/
def PosR (s : Bool) (c x : A) : Prop := RelMap (posSym s) ![c, x]
/-- `x` occurs negatively in the clause `c` of side `s`. -/
def NegR (s : Bool) (c x : A) : Prop := RelMap (negSym s) ![c, x]

theorem satWith_side (s : Bool) :
    SatWith A (clSym s) (posSym s) (negSym s) ↔
      ∃ ν : A → Prop, ∀ c, IsCl s c → ∃ x, (PosR s c x ∧ ν x) ∨ (NegR s c x ∧ ¬ν x) :=
  Iff.rfl

theorem satUnsat_iff :
    SATUNSAT A ↔ SatWith A (clSym false) (posSym false) (negSym false) ∧
      ¬SatWith A (clSym true) (posSym true) (negSym true) := Iff.rfl

end Sides

/-! ## Relation names and the examples -/

/-- The relation names: `nm s 4` is `Ends` of side `s`, `nm s (stepIdx p n)` is the step
relation of side `s` for a variable occurring positively (`p`) and/or negatively (`n`). -/
def nm (s : Bool) (i : Fin 5) : ℕ := 16 + 5 * s.toNat + i.val

/-- The index of the step relation of a variable with occurrence flags `p`, `n`. -/
def stepIdx (p n : Bool) : Fin 5 := ⟨2 * p.toNat + n.toNat, by cases p <;> cases n <;> decide⟩

/-- The value of the literal(s) of a variable with flags `p`, `n` under the value `v`. -/
def lit (p n v : Bool) : Bool := (p && v) || (n && !v)

/-- All quadruples of Booleans. -/
def allB4 : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun p => [false, true].flatMap fun n => [false, true].flatMap
    fun b => [false, true].map fun v => (p, n, b, v)

/-- All pairs of Booleans. -/
def allB2 : List (Bool × Bool) :=
  [false, true].flatMap fun p => [false, true].map fun n => (p, n)

/-- The Boolean gadget for side `s`. -/
def Bfacts (s : Bool) : List Problem.Atom :=
  ⟨nm s 4, [0, 1]⟩ :: allB4.map fun q =>
    ⟨nm s (stepIdx q.1 q.2.1), [q.2.2.1.toNat, q.2.2.2.toNat,
      (q.2.2.1 || lit q.1 q.2.1 q.2.2.2).toNat]⟩

/-- The all-zero instance for side `s`. -/
def Zfacts (s : Bool) : List Problem.Atom :=
  ⟨nm s 4, [0, 0]⟩ :: allB2.map fun q => ⟨nm s (stepIdx q.1 q.2), [0, 0, 0]⟩

/-- The example: the gadget on side `s`, all-zero on the other side. -/
def exE (s : Bool) : Problem.DataExample := ⟨Bfacts s ++ Zfacts (!s), []⟩

/-- The constant part of the tree: the two examples below a root. -/
def CT : T := .node .root false [exT .pos (exE false), exT .neg (exE true)]

/-! ## Atom groups -/

/-- The side of an atom group. -/
def side (g : Fin 6) : Bool := decide (3 ≤ g.val)

/-- The kind of an atom group: `0` first step, `1` step, `2` ends. -/
def akind (g : Fin 6) : Fin 3 := ⟨g.val % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The arity of the atoms of a group. -/
def arity (g : Fin 6) : ℕ := if akind g = 2 then 2 else 3

/-- The sort of a variable: side `s`, kind `kd` (`0` = `v`, `1` = `z`, `2` = `s`). -/
def sortIdx (s : Bool) (kd : Fin 3) : Fin 6 :=
  ⟨3 * s.toNat + kd.val, by cases s <;> simp <;> omega⟩

/-- The `j`-th argument of an atom of kind `ak`: its sort kind and the two coordinates (among
`c, x, y`) indexing it. -/
def tspec : Fin 3 → Fin 3 → Fin 3 × Fin 3 × Fin 3
  | 0, 0 => (1, 0, 0) | 0, 1 => (0, 1, 1) | 0, 2 => (2, 0, 1)
  | 1, 0 => (2, 0, 1) | 1, 1 => (0, 2, 2) | 1, 2 => (2, 0, 2)
  | 2, 0 => (1, 0, 0) | 2, 1 => (2, 0, 1) | 2, 2 => (0, 0, 0)

/-- The coordinate of the variable whose occurrence flags give the step relation. -/
def litc (ak : Fin 3) : Fin 3 := if ak = 0 then 1 else 2

section Order

variable (A : Type) [LinearOrder A]

/-- The indices of variables, ordered lexicographically. -/
abbrev V := Lex (Fin 6 × Lex (A × A))

/-- The indices of atoms: a group and three coordinates `c, x, y`. -/
abbrev AIdx := Lex (Fin 6 × Lex (A × Lex (A × A)))

variable {A}

/-- A variable index. -/
def mkV (σ : Fin 6) (a b : A) : V A := toLex (σ, toLex (a, b))

/-- An atom index. -/
def mkA (g : Fin 6) (c x y : A) : AIdx A := toLex (g, toLex (c, toLex (x, y)))

/-- The group of an atom index. -/
def aG (a : AIdx A) : Fin 6 := (ofLex a).1

/-- The coordinates of an atom index. -/
def aW (a : AIdx A) : Fin 3 → A :=
  ![(ofLex (ofLex a).2).1, (ofLex (ofLex (ofLex a).2).2).1, (ofLex (ofLex (ofLex a).2).2).2]

theorem mkA_surj (a : AIdx A) : a = mkA (aG a) (aW a 0) (aW a 1) (aW a 2) := rfl

theorem mkV_surj (w : V A) : w = mkV (ofLex w).1 (ofLex (ofLex w).2).1 (ofLex (ofLex w).2).2 :=
  rfl

theorem mkV_lt_mkV {σ σ' : Fin 6} {a b a' b' : A} :
    mkV σ a b < mkV σ' a' b' ↔ σ < σ' ∨ σ = σ' ∧ (a < a' ∨ a = a' ∧ b < b') := by
  simp [mkV, Prod.Lex.toLex_lt_toLex]

theorem mkV_le_mkV {σ σ' : Fin 6} {a b a' b' : A} :
    mkV σ a b ≤ mkV σ' a' b' ↔ σ < σ' ∨ σ = σ' ∧ (a < a' ∨ a = a' ∧ b ≤ b') := by
  simp [mkV, Prod.Lex.toLex_le_toLex]

theorem mkV_inj {σ σ' : Fin 6} {a b a' b' : A} :
    mkV σ a b = mkV σ' a' b' ↔ σ = σ' ∧ a = a' ∧ b = b' := by
  simp [mkV]

theorem mkA_lt_mkA {g g' : Fin 6} {c x y c' x' y' : A} :
    mkA g c x y < mkA g' c' x' y' ↔
      g < g' ∨ g = g' ∧ (c < c' ∨ c = c' ∧ (x < x' ∨ x = x' ∧ y < y')) := by
  simp [mkA, Prod.Lex.toLex_lt_toLex]

theorem mkA_inj {g g' : Fin 6} {c x y c' x' y' : A} :
    mkA g c x y = mkA g' c' x' y' ↔ g = g' ∧ c = c' ∧ x = x' ∧ y = y' := by
  simp [mkA]

/-- The minimum. -/
def IsMinP (x : A) : Prop := ∀ z, x ≤ z
/-- The maximum. -/
def IsMaxP (x : A) : Prop := ∀ z, z ≤ x
/-- The successor. -/
def SuccP (x y : A) : Prop := x < y ∧ ∀ z, ¬(x < z ∧ z < y)

end Order

section Inst

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Fintype A]

/-- The variable indices, in increasing order. -/
noncomputable def vList : List (V A) := (Finset.univ : Finset (V A)).sort (· ≤ ·)

/-- The number of a variable: a power of two, one-hot at its rank. -/
noncomputable def varNum (w : V A) : ℕ := 2 ^ (vList.idxOf w)

/-- The atom indices, in increasing order. -/
noncomputable def aList : List (AIdx A) := (Finset.univ : Finset (AIdx A)).sort (· ≤ ·)

/-- The atom index `(g, c, x, y)` (coordinates `w`) is an atom of the query. -/
def Valid (g : Fin 6) (w : Fin 3 → A) : Prop :=
  IsCl (side g) (w 0) ∧ (akind g = 0 → IsMinP (w 1) ∧ w 2 = w 1) ∧
    (akind g = 1 → SuccP (w 1) (w 2)) ∧ (akind g = 2 → IsMaxP (w 1) ∧ w 2 = w 1)

/-- The variable of the `j`-th argument of the atom `(g, w)`. -/
def target (g : Fin 6) (j : Fin 3) (w : Fin 3 → A) : V A :=
  mkV (sortIdx (side g) (tspec (akind g) j).1) (w (tspec (akind g) j).2.1)
    (w (tspec (akind g) j).2.2)

open Classical in
/-- The relation name of the atom `(g, w)`. -/
noncomputable def atomName (g : Fin 6) (w : Fin 3 → A) : ℕ :=
  if akind g = 2 then nm (side g) 4 else
    nm (side g) (stepIdx (decide (PosR (side g) (w 0) (w (litc (akind g)))))
      (decide (NegR (side g) (w 0) (w (litc (akind g))))))

/-- The argument positions of the atoms of a group. -/
def argIdx (g : Fin 6) : List (Fin 3) := (List.finRange 3).filter fun j => j.val < arity g

/-- The atom `(g, w)`. -/
noncomputable def atomOf (g : Fin 6) (w : Fin 3 → A) : Problem.Atom :=
  ⟨atomName g w, (argIdx g).map fun j => varNum (target g j w)⟩

variable (A) in
open Classical in
/-- The body of the query. -/
noncomputable def body : List Problem.Atom :=
  ((aList (A := A)).filter fun a => decide (Valid (aG a) (aW a))).map
    fun a => atomOf (aG a) (aW a)

variable (A) in
/-- The query (and the candidate). -/
noncomputable def query : Problem.CQ := ⟨[], body A⟩

variable (A) in
/-- The instance. -/
noncomputable def inst : Problem.Instance := ⟨query A, [exE false], [exE true], query A⟩

end Inst

end Red
