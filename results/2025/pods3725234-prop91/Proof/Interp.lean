import Spec
import DescriptiveComplexity.Ordered
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# The interpretation of `p`-BMCF instances in ordered marked graphs

Following the proof of Proposition 9.1 of the paper, a marked graph `G` (a Vertex Cover
instance whose threshold `k` is the number of marked vertices) is mapped to the matrix `B` whose
rows are the edges of `G` (one per ordered pair `(x, y)`, `x ≠ y`, with `adj x y`), with a `1`
in the column of each endpoint, extended by a column of all `1`s (the column `star`), and the
budget `ℓ = k + 1`. To the paper's construction, which reduces from a variant of Vertex Cover
allowing `p` uncovered edges, we add `p` rows of zeros, which are never light; so all edge
rows must be light, and plain Vertex Cover reduces directly.

Elements of the interpreted structure are tagged pairs `(t, (a, b))`:

* `edge`: row `(x, y)` when `x ≠ y` and `adj x y`;
* `zero i` (`i < p`): row of zeros, on the pair `(m, m)` with `m` the minimum;
* `vcol`: the column of vertex `z`, on the pair `(z, z)`;
* `star`: the all-ones column, on `(m, m)`;
* `bud`: a budget unit for each marked vertex `z`, on `(z, z)`;
* `bstar`: one more budget unit, on `(m, m)`.
-/

namespace BMCFRed

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The tags of the interpretation. -/
inductive BTag (p : ℕ) : Type
  | edge
  | zero (i : Fin p)
  | vcol
  | star
  | bud
  | bstar
  deriving DecidableEq, Fintype

instance (p : ℕ) : Nonempty (BTag p) := ⟨.edge⟩

/-- The base language: ordered marked graphs. -/
abbrev Lo : Language := Language.markedGraph.sum Language.order

section Formulas

variable {α : Type} {p : ℕ}

/-- Equality of two variables. -/
noncomputable def eqF (a b : α) : Lo.Formula α := Term.equal (Term.var a) (Term.var b)

/-- The adjacency symbol in the ordered expansion. -/
abbrev adjSym : Lo.Relations 2 := Sum.inl mgAdj

/-- The mark symbol in the ordered expansion. -/
abbrev markSym : Lo.Relations 1 := Sum.inl mgMarked

/-- Adjacency. -/
noncomputable def adjF (a b : α) : Lo.Formula α :=
  Relations.formula₂ adjSym (Term.var a) (Term.var b)

/-- Mark. -/
noncomputable def markF (a : α) : Lo.Formula α :=
  Relations.formula₁ markSym (Term.var a)

/-- Rows. -/
noncomputable def rowF : BTag p → α → α → Lo.Formula α
  | .edge, a, b => ∼(eqF a b) ⊓ adjF a b
  | .zero _, a, b => eqF a b ⊓ minF a
  | _, _, _ => ⊥

/-- Columns. -/
noncomputable def colF : BTag p → α → α → Lo.Formula α
  | .vcol, a, b => eqF a b
  | .star, a, b => eqF a b ⊓ minF a
  | _, _, _ => ⊥

/-- Budget units. -/
noncomputable def budF : BTag p → α → α → Lo.Formula α
  | .bud, a, b => eqF a b ⊓ markF a
  | .bstar, a, b => eqF a b ⊓ minF a
  | _, _, _ => ⊥

/-- Entries `1`. -/
noncomputable def oneF : BTag p → BTag p → α → α → α → α → Lo.Formula α
  | .edge, .vcol, a, b, c, d => (rowF (p := p) .edge a b ⊓ eqF c d) ⊓ (eqF c a ⊔ eqF c b)
  | .edge, .star, a, b, c, d => rowF (p := p) .edge a b ⊓ colF (p := p) .star c d
  | _, _, _, _, _, _ => ⊥

end Formulas

/-- The interpretation. -/
noncomputable def interp (p : ℕ) : FOInterpretation Lo Language.bmcf (BTag p) 2 where
  relFormula {n} R :=
    match n, R with
    | _, .row => fun t => rowF (t 0) ((0 : Fin 1), (0 : Fin 2)) (0, 1)
    | _, .col => fun t => colF (t 0) ((0 : Fin 1), (0 : Fin 2)) (0, 1)
    | _, .cell => fun t => rowF (t 0) ((0 : Fin 2), (0 : Fin 2)) (0, 1) ⊓ colF (t 1) (1, 0) (1, 1)
    | _, .one => fun t => oneF (t 0) (t 1) ((0 : Fin 2), (0 : Fin 2)) (0, 1) (1, 0) (1, 1)
    | _, .inRange => fun t => colF (t 0) ((0 : Fin 1), (0 : Fin 2)) (0, 1)
    | _, .budget => fun t => budF (t 0) ((0 : Fin 1), (0 : Fin 2)) (0, 1)
    | _, .neg => fun _ => ⊥

section Semantics

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A] {p : ℕ}

/-- Rows, semantically. -/
def RowS : BTag p → (Fin 2 → A) → Prop
  | .edge, w => w 0 ≠ w 1 ∧ MGAdj (w 0) (w 1)
  | .zero _, w => w 0 = w 1 ∧ ∀ a, w 0 ≤ a
  | _, _ => False

/-- Columns, semantically. -/
def ColS : BTag p → (Fin 2 → A) → Prop
  | .vcol, w => w 0 = w 1
  | .star, w => w 0 = w 1 ∧ ∀ a, w 0 ≤ a
  | _, _ => False

/-- Budget units, semantically. -/
def BudS : BTag p → (Fin 2 → A) → Prop
  | .bud, w => w 0 = w 1 ∧ MGMarked (w 0)
  | .bstar, w => w 0 = w 1 ∧ ∀ a, w 0 ≤ a
  | _, _ => False

/-- Entries `1`, semantically. -/
def OneS : BTag p → BTag p → (Fin 2 → A) → (Fin 2 → A) → Prop
  | .edge, .vcol, w, v => (RowS (p := p) .edge w ∧ v 0 = v 1) ∧ (v 0 = w 0 ∨ v 0 = w 1)
  | .edge, .star, w, v => RowS (p := p) .edge w ∧ ColS (p := p) .star v
  | _, _, _, _ => False

section Realize

variable {α : Type} {v : α → A}

@[simp]
theorem realize_eqF {x y : α} : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp]
theorem realize_adjF {x y : α} : (adjF x y).Realize v ↔ MGAdj (v x) (v y) := by
  rw [adjF, Formula.realize_rel₂]
  exact Iff.rfl

@[simp]
theorem realize_markF {x : α} : (markF x).Realize v ↔ MGMarked (v x) := by
  rw [markF, Formula.realize_rel₁]
  exact Iff.rfl

end Realize

/-- A point of the interpreted structure. -/
def pt (t : BTag p) (w : Fin 2 → A) : (interp p).Map A := (t, w)

theorem row_iff (t : BTag p) (w : Fin 2 → A) : BMRow (pt t w) ↔ RowS t w := by
  unfold BMRow
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [pt, interp, rowF, RowS]

theorem col_iff (t : BTag p) (w : Fin 2 → A) : BMCol (pt t w) ↔ ColS t w := by
  unfold BMCol
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [pt, interp, colF, ColS]

theorem inRange_iff (t : BTag p) (w : Fin 2 → A) : BMInRange (pt t w) ↔ ColS t w := by
  unfold BMInRange
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [pt, interp, colF, ColS]

theorem budget_iff (t : BTag p) (w : Fin 2 → A) : BMBudget (pt t w) ↔ BudS t w := by
  unfold BMBudget
  rw [FOInterpretation.relMap_map]
  cases t <;> simp [pt, interp, budF, BudS]

theorem neg_iff (t : BTag p) (w : Fin 2 → A) : ¬BMNeg (pt t w) := by
  unfold BMNeg
  rw [FOInterpretation.relMap_map]
  simp [pt, interp]

theorem cell_iff (t t' : BTag p) (w w' : Fin 2 → A) :
    BMCell (pt t w) (pt t' w') ↔ RowS t w ∧ ColS t' w' := by
  unfold BMCell
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [pt, interp, rowF, colF, RowS, ColS]

theorem one_iff (t t' : BTag p) (w w' : Fin 2 → A) :
    BMOne (pt t w) (pt t' w') ↔ OneS t t' w w' := by
  unfold BMOne
  rw [FOInterpretation.relMap_map]
  cases t <;> cases t' <;> simp [pt, interp, oneF, OneS, rowF, colF, RowS, ColS]

end Semantics

end BMCFRed
