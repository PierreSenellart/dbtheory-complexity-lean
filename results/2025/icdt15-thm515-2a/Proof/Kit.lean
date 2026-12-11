import Proof.HardSem
import DescriptiveComplexity.Ordered

/-!
# First-order formulas over ordered wide tile systems, for the interpretation
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

/-- The ordered vocabulary of wide tile systems. -/
abbrev Lw : Language := Language.wtile.sum Language.order

section Kit

variable {α : Type}

/-- A unary symbol of the instance. -/
noncomputable def r1 (R : Language.wtile.Relations 1) (x : α) : Lw.Formula α :=
  Relations.formula₁ (show Lw.Relations 1 from Sum.inl R) (Term.var x)

/-- A binary symbol of the instance. -/
noncomputable def r2 (R : Language.wtile.Relations 2) (x y : α) : Lw.Formula α :=
  Relations.formula₂ (show Lw.Relations 2 from Sum.inl R) (Term.var x) (Term.var y)

/-- The ambient order. -/
noncomputable def leO (x y : α) : Lw.Formula α :=
  Relations.formula₂ leSymb (Term.var x) (Term.var y)

/-- Equality. -/
noncomputable def eqF (x y : α) : Lw.Formula α := Term.equal (Term.var x) (Term.var y)

/-- The least element. -/
noncomputable def isMF (x : α) : Lw.Formula α := (leO (Sum.inl x) (Sum.inr 0)).iAlls (Fin 1)

/-- A Boolean constant. -/
noncomputable def bF (b : Bool) : Lw.Formula α := if b then ⊤ else ⊥

/-- The strict order of the instance. -/
noncomputable def ltW (x y : α) : Lw.Formula α := r2 wtLe x y ⊓ ∼(r2 wtLe y x)

/-- The bottom row is described at `x`. -/
noncomputable def hasFirstF (x : α) : Lw.Formula α :=
  (r2 wtFirst (Sum.inl x) (Sum.inr 0)).iExs (Fin 1)

/-- `d` is in the cell of `u`. -/
noncomputable def inSegF (d u : α) : Lw.Formula α := r2 wtLe d u ⊓ hasFirstF d

/-- The cell of `u` is a position. -/
noncomputable def goodF (u : α) : Lw.Formula α :=
  hasFirstF u ⊓ ((inSegF (Sum.inr 0) (Sum.inl u)).imp (r1 wtDig (Sum.inr 0))).iAlls (Fin 1)

/-- The bit pattern of an increment. -/
noncomputable def hpatF (d d' : α) (a a' : Bool) : Lw.Formula α :=
  (ltW d d' ⊓ bF (a == a')) ⊔ ((eqF d d' ⊓ (bF (!a) ⊓ bF a')) ⊔ (ltW d' d ⊓ (bF a ⊓ bF (!a'))))

/-- The order of the instance is linear. -/
noncomputable def linF : Lw.Formula α :=
  (r2 wtLe (Sum.inr 0) (Sum.inr 0) : Lw.Formula (α ⊕ Fin 1)).iAlls (Fin 1) ⊓
  (((r2 wtLe (Sum.inr 0) (Sum.inr 1) ⊓ r2 wtLe (Sum.inr 1) (Sum.inr 2)).imp
      (r2 wtLe (Sum.inr 0) (Sum.inr 2)) : Lw.Formula (α ⊕ Fin 3)).iAlls (Fin 3) ⊓
  (((r2 wtLe (Sum.inr 0) (Sum.inr 1) ⊓ r2 wtLe (Sum.inr 1) (Sum.inr 0)).imp
      (eqF (Sum.inr 0) (Sum.inr 1)) : Lw.Formula (α ⊕ Fin 2)).iAlls (Fin 2) ⊓
  ((r2 wtLe (Sum.inr 0) (Sum.inr 1) ⊔ r2 wtLe (Sum.inr 1) (Sum.inr 0) :
      Lw.Formula (α ⊕ Fin 2)).iAlls (Fin 2))))

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_r1 (R : Language.wtile.Relations 1) (x : α) :
    (r1 R x).Realize v ↔ RelMap R ![v x] := by
  rw [r1, Formula.realize_rel₁]
  simp only [Term.realize_var]
  rfl

@[simp] theorem realize_r2 (R : Language.wtile.Relations 2) (x y : α) :
    (r2 R x y).Realize v ↔ RelMap R ![v x, v y] := by
  rw [r2, Formula.realize_rel₂]
  simp only [Term.realize_var]
  rfl

@[simp] theorem realize_leO (x y : α) : (leO x y).Realize v ↔ v x ≤ v y := by
  rw [leO, Formula.realize_rel₂, relMap_leSymb]; rfl

@[simp] theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp] theorem realize_isMF (x : α) : (isMF x).Realize v ↔ IsM (v x) := by
  simp only [isMF, Formula.realize_iAlls, realize_leO, Sum.elim_inl, Sum.elim_inr, IsM]
  exact ⟨fun h y => h fun _ => y, fun h i => h _⟩

@[simp] theorem realize_bF (b : Bool) : (bF b : Lw.Formula α).Realize v ↔ b = true := by
  cases b <;> simp [bF]

@[simp] theorem realize_ltW (x y : α) : (ltW x y).Realize v ↔ WMLt WTLe (v x) (v y) := by
  simp only [ltW, Formula.realize_inf, Formula.realize_not, realize_r2]; rfl

@[simp] theorem realize_hasFirstF (x : α) : (hasFirstF x).Realize v ↔ WTHasFirst (v x) := by
  simp only [hasFirstF, Formula.realize_iExs, realize_r2, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨t, h⟩ => ⟨fun _ => t, h⟩⟩

@[simp] theorem realize_inSegF (d u : α) : (inSegF d u).Realize v ↔ InSeg (v d) (v u) := by
  simp only [inSegF, Formula.realize_inf, realize_r2, realize_hasFirstF]; rfl

@[simp] theorem realize_goodF (u : α) : (goodF u).Realize v ↔ Good (v u) := by
  simp only [goodF, Formula.realize_inf, realize_hasFirstF, Formula.realize_iAlls,
    Formula.realize_imp, realize_inSegF, realize_r1, Sum.elim_inl, Sum.elim_inr, Good]
  exact and_congr Iff.rfl ⟨fun h y hy => h (fun _ => y) hy, fun h i hi => h _ hi⟩

@[simp] theorem realize_hpatF (d d' : α) (a a' : Bool) :
    (hpatF d d' a a').Realize v ↔ HPat (v d) (v d') a a' := by
  cases a <;> cases a' <;> simp [hpatF, HPat]

@[simp] theorem realize_linF : (linF : Lw.Formula α).Realize v ↔ Lin A := by
  simp only [linF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_sup, realize_r2, realize_eqF, Sum.elim_inr]
  refine and_congr ⟨fun h a => h fun _ => a, fun h i => h _⟩ (and_congr ?_ (and_congr ?_ ?_))
  · exact ⟨fun h a b c h1 h2 => h ![a, b, c] ⟨h1, h2⟩, fun h i hi => h _ _ _ hi.1 hi.2⟩
  · exact ⟨fun h a b h1 h2 => h ![a, b] ⟨h1, h2⟩, fun h i hi => h _ _ hi.1 hi.2⟩
  · exact ⟨fun h a b => h ![a, b], fun h i => h _ _⟩

end Kit

end Proof
