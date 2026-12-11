import DescriptiveComplexity.OrderedComposition

/-!
# Formula building blocks over ordered structures
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

section Blocks

variable {L : FirstOrder.Language.{0, 0}} {α : Type}

/-- `a = b`. -/
def fEq (a b : α) : (L.sum Language.order).Formula α := Term.equal (Term.var a) (Term.var b)
/-- `a ≤ b`. -/
def fLe (a b : α) : (L.sum Language.order).Formula α :=
  Relations.formula₂ leSymb (Term.var a) (Term.var b)
/-- `a < b`. -/
def fLt (a b : α) : (L.sum Language.order).Formula α := fLe a b ⊓ ∼(fEq a b)
/-- `a` is the least element. -/
def fBot (a : α) : (L.sum Language.order).Formula α :=
  BoundedFormula.all (Relations.boundedFormula₂ leSymb (Term.var (Sum.inl a)) (Term.var (Sum.inr 0)))
/-- Lexicographic strict comparison of two tuples of variables. -/
noncomputable def fTupLt {d : ℕ} (u w : Fin d → α) : (L.sum Language.order).Formula α :=
  Formula.iSup fun j : Fin d =>
    (Formula.iInf fun i : {i : Fin d // i < j} => fEq (u i.1) (w i.1)) ⊓ fLt (u j) (w j)
/-- Equality of two tuples of variables on the positions satisfying `P`. -/
noncomputable def fTupEq {d : ℕ} (P : Fin d → Prop) (u w : Fin d → α) :
    (L.sum Language.order).Formula α :=
  Formula.iInf fun i : {i : Fin d // P i} => fEq (u i.1) (w i.1)
/-- All the positions satisfying `P` are the least element. -/
noncomputable def fBots {d : ℕ} (P : Fin d → Prop) (u : Fin d → α) :
    (L.sum Language.order).Formula α :=
  Formula.iInf fun i : {i : Fin d // P i} => fBot (u i.1)
/-- Universal quantification over a `d`-tuple. -/
noncomputable def fAllTup (d : ℕ) (ψ : (L.sum Language.order).Formula (α ⊕ Fin d)) :
    (L.sum Language.order).Formula α :=
  Formula.iAlls (Fin d) ψ

variable {A : Type} [L.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_fEq {a b : α} : (fEq (L := L) a b).Realize v ↔ v a = v b := by
  simp [fEq]

@[simp] theorem realize_fLe {a b : α} : (fLe (L := L) a b).Realize v ↔ v a ≤ v b := by
  simp [fLe, Formula.realize_rel₂]

@[simp] theorem realize_fLt {a b : α} : (fLt (L := L) a b).Realize v ↔ v a < v b := by
  simp [fLt, lt_iff_le_and_ne]

@[simp] theorem realize_fBot {a : α} : (fBot (L := L) a).Realize v ↔ ∀ w, v a ≤ w := by
  simp only [fBot, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_rel₂]
  simp [Fin.snoc]

@[simp] theorem realize_fTupLt {d : ℕ} {u w : Fin d → α} :
    (fTupLt (L := L) u w).Realize v ↔ toLex (v ∘ u) < toLex (v ∘ w) := by
  simp only [fTupLt, Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf,
    realize_fEq, realize_fLt, Subtype.forall]
  rfl

@[simp] theorem realize_fTupEq {d : ℕ} {P : Fin d → Prop} {u w : Fin d → α} :
    (fTupEq (L := L) P u w).Realize v ↔ ∀ i, P i → v (u i) = v (w i) := by
  simp [fTupEq]

@[simp] theorem realize_fBots {d : ℕ} {P : Fin d → Prop} {u : Fin d → α} :
    (fBots (L := L) P u).Realize v ↔ ∀ i, P i → ∀ w, v (u i) ≤ w := by
  simp [fBots]

@[simp] theorem realize_fAllTup {d : ℕ} {ψ : (L.sum Language.order).Formula (α ⊕ Fin d)} :
    (fAllTup d ψ).Realize v ↔ ∀ z : Fin d → A, ψ.Realize (Sum.elim v z) := by
  simp only [fAllTup, Formula.realize_iAlls]

end Blocks

end Proof
