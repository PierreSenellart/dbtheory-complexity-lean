import Proof.ModelCorrect
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Ordered
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# The hardness reduction, as an ordered first-order interpretation

Vertex Cover (on marked graphs) reduces to `k-Counterfactual Explanation({0,1}, D_H)`
on well-formed structures, for every fixed odd `k = 2p + 1`; the interpreted structure
is the model `Proof.R0` of `Proof.Model`.
-/

set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The source vocabulary: marked graphs with a linear order. -/
abbrev Lo : FirstOrder.Language.{0, 0} := Language.markedGraph.sum Language.order

section Formulas

variable {p : ℕ} {α : Type}

/-- The adjacency symbol of the source. -/
abbrev oAdj : Lo.Relations 2 := Sum.inl mgAdj

/-- The mark symbol of the source. -/
abbrev oMk : Lo.Relations 1 := Sum.inl mgMarked

/-- Adjacency. -/
noncomputable def adjF (x y : α) : Lo.Formula α :=
  Relations.formula₂ oAdj (Term.var x) (Term.var y)

/-- The mark. -/
noncomputable def markF (x : α) : Lo.Formula α :=
  Relations.formula₁ oMk (Term.var x)

/-- Equality. -/
def eqF (x y : α) : Lo.Formula α := Term.equal (Term.var x) (Term.var y)

/-- Positive vector elements. -/
noncomputable def plusF : Tg p → α → α → Lo.Formula α
  | .edge _, x, y => ltF x y ⊓ (adjF x y ⊔ adjF y x)
  | .star _, x, y => minF x ⊓ minF y
  | _, _, _ => ⊥

/-- Negative vector elements. -/
noncomputable def minusF : Tg p → α → α → Lo.Formula α
  | .neg _, x, y => minF x ⊓ minF y
  | _, _, _ => ⊥

/-- Coordinate elements. -/
noncomputable def posF : Tg p → α → α → Lo.Formula α
  | .vtx, x, y => eqF x y
  | .w _, x, y => minF x ⊓ minF y
  | .g _, x, y => minF x ⊓ minF y
  | .h, x, y => minF x ⊓ minF y
  | .h', x, y => minF x ⊓ minF y
  | _, _, _ => ⊥

/-- The shape of `one`. -/
noncomputable def linkF : Tg p → Tg p → α → α → α → Lo.Formula α
  | .edge _, .vtx, x, y, z => eqF z x ⊔ eqF z y
  | .edge i, .w i', _, _, _ => if i' = i then ⊥ else ⊤
  | .star _, .h, _, _, _ => ⊤
  | .star _, .h', _, _, _ => ⊤
  | .star i, .w i', _, _, _ => if i' = i then ⊥ else ⊤
  | .neg _, .w _, _, _, _ => ⊤
  | .neg j, .g j', _, _, _ => if j' = j then ⊤ else ⊥
  | _, _, _, _, _ => ⊥

/-- The `ell` marks. -/
noncomputable def ellF : Tg p → α → α → Lo.Formula α
  | .vtx, x, y => eqF x y ⊓ markF x
  | .h, x, y => minF x ⊓ minF y
  | _, _, _ => ⊥

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {v : α → A}

/-- The adjacency predicate of a marked graph. -/
def gAdj (A : Type) [Language.markedGraph.Structure A] (a b : A) : Prop := RelMap mgAdj ![a, b]

/-- The mark predicate of a marked graph. -/
def gMk (A : Type) [Language.markedGraph.Structure A] (a : A) : Prop := RelMap mgMarked ![a]

@[simp] theorem realize_adjF (x y : α) : (adjF x y).Realize v ↔ gAdj A (v x) (v y) := by
  rw [adjF, Formula.realize_rel₂]; simp [gAdj]

@[simp] theorem realize_markF (x : α) : (markF x).Realize v ↔ gMk A (v x) := by
  rw [markF, Formula.realize_rel₁]; simp [gMk]

@[simp] theorem realize_eqF (x y : α) : (eqF x y : Lo.Formula α).Realize v ↔ v x = v y := by
  rw [eqF, Formula.realize_equal]; rfl

theorem realize_plusF (t : Tg p) (x y : α) :
    (plusF t x y).Realize v ↔ plusP (gAdj A) t (v x) (v y) := by
  cases t <;> simp [plusF, plusP, IsMn, Formula.realize_bot]

theorem realize_minusF (t : Tg p) (x y : α) :
    (minusF t x y).Realize v ↔ minusP t (v x) (v y) := by
  cases t <;> simp [minusF, minusP, IsMn, Formula.realize_bot]

theorem realize_posF (t : Tg p) (x y : α) :
    (posF t x y).Realize v ↔ posP t (v x) (v y) := by
  cases t <;> simp [posF, posP, IsMn, Formula.realize_bot]

theorem realize_linkF (t t' : Tg p) (x y z : α) :
    (linkF t t' x y z).Realize v ↔ linkP t t' (v x) (v y) (v z) := by
  cases t <;> cases t' <;> simp [linkF, linkP, Formula.realize_bot, Formula.realize_top]
  all_goals (split_ifs <;> simp_all [Formula.realize_bot, Formula.realize_top])
  
theorem realize_ellF (t : Tg p) (x y : α) :
    (ellF t x y).Realize v ↔ ellP (gMk A) t (v x) (v y) := by
  cases t <;> simp [ellF, ellP, IsMn, Formula.realize_bot]

end Formulas

/-- The interpretation of the reduction. -/
noncomputable def cfInterp (p : ℕ) : FOInterpretation Lo Language.counterfactual (Tg p) 2 where
  relFormula {n} R :=
    match n, R with
    | _, .plus => fun t => plusF (t 0) (0, 0) (0, 1)
    | _, .minus => fun t => minusF (t 0) (0, 0) (0, 1)
    | _, .pos => fun t => posF (t 0) (0, 0) (0, 1)
    | _, .one => fun t => (plusF (t 0) (0, 0) (0, 1) ⊔ minusF (t 0) (0, 0) (0, 1)) ⊓
        (posF (t 1) (1, 0) (1, 1) ⊓ linkF (t 0) (t 1) (0, 0) (0, 1) (1, 0))
    | _, .coord => fun t => (plusF (t 0) (0, 0) (0, 1) ⊔ minusF (t 0) (0, 0) (0, 1)) ⊓
        posF (t 1) (1, 0) (1, 1)
    | _, .xone => fun t => posF (t 0) (0, 0) (0, 1)
    | _, .xcoord => fun t => posF (t 0) (0, 0) (0, 1)
    | _, .ell => fun t => ellF (t 0) (0, 0) (0, 1)

section Bridge

variable {p : ℕ} (A : Type) [Language.markedGraph.Structure A] [LinearOrder A]

theorem relsOf_map : relsOf ((cfInterp p).Map A) = (R0 (gAdj A) (gMk A) : Rels (U p A)) := by
  unfold relsOf R0
  congr 1 <;> funext e <;> try funext e'
  all_goals apply propext
  all_goals rw [FOInterpretation.relMap_map]
  all_goals simp [cfInterp, realize_plusF, realize_minusF, realize_posF, realize_linkF,
    realize_ellF]

end Bridge

end Proof
