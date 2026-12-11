import Proof.Yes

/-! # The formulas of the interpretation -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open FirstOrder Language Structure Spec Problem DescriptiveComplexity

/-- The input vocabulary: digraphs with a linear order. -/
abbrev L0 : FirstOrder.Language.{0, 0} := FirstOrder.Language.digraph.sum FirstOrder.Language.order

/-- The arc symbol of the input vocabulary. -/
def arcSym : L0.Relations 2 := Sum.inl dgArc

section Formulas

variable {γ : Type}

/-- `x ≤ y`. -/
noncomputable def leF (x y : γ) : L0.Formula γ :=
  Relations.formula₂ leSymb (Term.var x) (Term.var y)

/-- `x < y`. -/
noncomputable def ltF (x y : γ) : L0.Formula γ := ∼(leF y x)

/-- `x = y`. -/
noncomputable def eqF (x y : γ) : L0.Formula γ := Term.equal (Term.var x) (Term.var y)

/-- `x` is the least element. -/
noncomputable def isMinF (x : γ) : L0.Formula γ :=
  Formula.iAlls (Fin 1) (leF (Sum.inl x) (Sum.inr 0))

/-- `y` is the successor of `x`. -/
noncomputable def succF (x y : γ) : L0.Formula γ :=
  ltF x y ⊓ Formula.iAlls (Fin 1) (∼(ltF (Sum.inl x) (Sum.inr 0) ⊓ ltF (Sum.inr 0) (Sum.inl y)))

/-- There is an arc from `x` to `y`. -/
noncomputable def arcF (x y : γ) : L0.Formula γ :=
  Relations.formula₂ arcSym (Term.var x) (Term.var y)

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
  {v : γ → A}

@[simp] theorem realize_leF (x y : γ) : (leF x y).Realize v ↔ v x ≤ v y := by
  simp [leF, Formula.realize_rel₂]

@[simp] theorem realize_ltF (x y : γ) : (ltF x y).Realize v ↔ v x < v y := by
  simp [ltF]

@[simp] theorem realize_eqF (x y : γ) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_isMinF (x : γ) : (isMinF x).Realize v ↔ v x = bot A := by
  rw [isMinF, Formula.realize_iAlls]
  simp only [realize_leF, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact le_antisymm (h fun _ => bot A) (bot_le _)
  · intro h i
    rw [h]
    exact bot_le _

@[simp] theorem realize_succF (x y : γ) : (succF x y).Realize v ↔ IsSucc (v x) (v y) := by
  rw [succF, Formula.realize_inf, Formula.realize_iAlls]
  simp only [realize_ltF, Formula.realize_not, Formula.realize_inf, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun z => h2 fun _ => z⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i => h2 (i 0)⟩

@[simp] theorem realize_arcF (x y : γ) : (arcF x y).Realize v ↔ DGArc (v x) (v y) := by
  unfold arcF
  rw [Formula.realize_rel₂]
  simp only [Term.realize_var]
  exact DescriptiveComplexity.relMap_sumInl (L := Language.digraph) dgArc _

end Formulas

end Proof
