import Proof.Abstract
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Ordered

/-!
# Conditions on tuples of elements, and their first-order formulas

The defining formulas of the interpretation are all generated from a small language of
conditions on `n` elements of a wide-tile instance. A condition has a meaning (`Cond.eval`)
and a first-order formula over the ordered wide-tile vocabulary (`Cond.toF`), and the formula
realizes the meaning (`Cond.realize_toF`).
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure

/-- The ordered wide-tile vocabulary. -/
abbrev WL : Language := Language.wtile.sum Language.order

/-- A unary wide-tile symbol, in the ordered vocabulary. -/
abbrev wsym1 (r : Language.wtile.Relations 1) : WL.Relations 1 := Sum.inl r

/-- A binary wide-tile symbol, in the ordered vocabulary. -/
abbrev wsym2 (r : Language.wtile.Relations 2) : WL.Relations 2 := Sum.inl r

section Formulas

variable {α : Type}

/-- A unary wide-tile atom. -/
noncomputable def rel1F (r : Language.wtile.Relations 1) (x : α) : WL.Formula α :=
  Relations.formula₁ (wsym1 r) (Term.var x)

/-- A binary wide-tile atom. -/
noncomputable def rel2F (r : Language.wtile.Relations 2) (x y : α) : WL.Formula α :=
  Relations.formula₂ (wsym2 r) (Term.var x) (Term.var y)

/-- Equality. -/
noncomputable def eqF (x y : α) : WL.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `x` has a bottom-row tile. -/
noncomputable def hasFirstF (x : α) : WL.Formula α :=
  Formula.iExs (Fin 1) (rel2F wtFirst (Sum.inl x) (Sum.inr (0 : Fin 1)))

/-- The segment cut by `x` is an address. -/
noncomputable def segOKF (x : α) : WL.Formula α :=
  hasFirstF x ⊓ Formula.iAlls (Fin 1) ((hasFirstF (Sum.inr (0 : Fin 1)) ⟹
    (rel2F wtLe (Sum.inr 0) (Sum.inl x) ⟹ rel1F wtDig (Sum.inr 0))) : WL.Formula (α ⊕ Fin 1))

/-- A one bit at `x` shows that the address is no segment. -/
noncomputable def violOneF (x : α) : WL.Formula α :=
  ∼(hasFirstF x) ⊔ Formula.iExs (Fin 1) ((hasFirstF (Sum.inr (0 : Fin 1)) ⊓
    ∼(rel1F wtDig (Sum.inr 0)) ⊓ rel2F wtLe (Sum.inr 0) (Sum.inl x) ⊓
    ∼(eqF (Sum.inr 0) (Sum.inl x))) : WL.Formula (α ⊕ Fin 1))

/-- `x` is the least digit. -/
noncomputable def firstDigF (x : α) : WL.Formula α :=
  rel1F wtDig x ⊓ Formula.iAlls (Fin 1) ((rel1F wtDig (Sum.inr (0 : Fin 1)) ⟹
    rel2F wtLe (Sum.inl x) (Sum.inr 0)) : WL.Formula (α ⊕ Fin 1))

/-- `x` is the greatest digit. -/
noncomputable def lastDigF (x : α) : WL.Formula α :=
  rel1F wtDig x ⊓ Formula.iAlls (Fin 1) ((rel1F wtDig (Sum.inr (0 : Fin 1)) ⟹
    rel2F wtLe (Sum.inr 0) (Sum.inl x)) : WL.Formula (α ⊕ Fin 1))

/-- `y` is the next digit after `x`. -/
noncomputable def consecDigF (x y : α) : WL.Formula α :=
  rel1F wtDig x ⊓ rel1F wtDig y ⊓ ∼(eqF x y) ⊓ rel2F wtLe x y ⊓
    Formula.iAlls (Fin 1) ((rel1F wtDig (Sum.inr (0 : Fin 1)) ⟹
      (rel2F wtLe (Sum.inl x) (Sum.inr 0) ⟹ (rel2F wtLe (Sum.inr 0) (Sum.inl y) ⟹
        (eqF (Sum.inr 0) (Sum.inl x) ⊔ eqF (Sum.inr 0) (Sum.inl y))))) : WL.Formula (α ⊕ Fin 1))

/-- There is no digit. -/
noncomputable def noDigF : WL.Formula α :=
  Formula.iAlls (Fin 1) (∼(rel1F wtDig (Sum.inr (0 : Fin 1))) : WL.Formula (α ⊕ Fin 1))

/-- The order of the instance is linear. -/
noncomputable def linF : WL.Formula α :=
  Formula.iAlls (Fin 3) ((rel2F wtLe (Sum.inr (0 : Fin 3)) (Sum.inr 0)) ⊓
    (rel2F wtLe (Sum.inr 0) (Sum.inr 1) ⟹ (rel2F wtLe (Sum.inr 1) (Sum.inr 2) ⟹
      rel2F wtLe (Sum.inr 0) (Sum.inr 2))) ⊓
    (rel2F wtLe (Sum.inr 0) (Sum.inr 1) ⟹ (rel2F wtLe (Sum.inr 1) (Sum.inr 0) ⟹
      eqF (Sum.inr 0) (Sum.inr 1))) ⊓
    (rel2F wtLe (Sum.inr 0) (Sum.inr 1) ⊔ rel2F wtLe (Sum.inr 1) (Sum.inr 0)) :
      WL.Formula (α ⊕ Fin 3))

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] {v : α → A}

@[simp]
theorem realize_rel1F (r : Language.wtile.Relations 1) (x : α) :
    (rel1F r x).Realize v ↔ RelMap r ![v x] := by
  rw [rel1F, Formula.realize_rel₁, DescriptiveComplexity.relMap_sumInl]
  simp only [Term.realize_var]

@[simp]
theorem realize_rel2F (r : Language.wtile.Relations 2) (x y : α) :
    (rel2F r x y).Realize v ↔ RelMap r ![v x, v y] := by
  rw [rel2F, Formula.realize_rel₂, DescriptiveComplexity.relMap_sumInl]
  simp only [Term.realize_var]

@[simp]
theorem realize_eqF (x y : α) : (eqF x y).Realize v ↔ v x = v y := by
  simp [eqF]

@[simp]
theorem realize_hasFirstF (x : α) : (hasFirstF x).Realize v ↔ ∃ t, WTFirst (v x) t := by
  simp only [hasFirstF, Formula.realize_iExs, realize_rel2F, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨t, h⟩ => ⟨fun _ => t, h⟩⟩

@[simp]
theorem realize_segOKF (x : α) : (segOKF x).Realize v ↔ segOK (tsysOf A) (v x) := by
  simp only [segOKF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    realize_hasFirstF, realize_rel2F, realize_rel1F, Sum.elim_inl, Sum.elim_inr]
  unfold segOK TSys.hasFirst
  simp only [tsysOf, WTFirst, WTLe, WTDig]
  exact and_congr Iff.rfl ⟨fun h y => h (fun _ => y), fun h i => h (i 0)⟩

@[simp]
theorem realize_violOneF (x : α) : (violOneF x).Realize v ↔ violOne (tsysOf A) (v x) := by
  simp only [violOneF, Formula.realize_sup, Formula.realize_not, Formula.realize_iExs,
    Formula.realize_inf, realize_hasFirstF, realize_rel2F, realize_rel1F, realize_eqF,
    Sum.elim_inl, Sum.elim_inr]
  unfold violOne TSys.hasFirst
  simp only [tsysOf, WTFirst, WTLe, WTDig]
  exact or_congr Iff.rfl ⟨fun ⟨i, h⟩ => ⟨i 0, by tauto⟩, fun ⟨y, h⟩ => ⟨fun _ => y, by tauto⟩⟩

@[simp]
theorem realize_firstDigF (x : α) : (firstDigF x).Realize v ↔ FirstDig (tsysOf A) (v x) := by
  simp only [firstDigF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    realize_rel2F, realize_rel1F, Sum.elim_inl, Sum.elim_inr]
  unfold FirstDig
  simp only [tsysOf, WTLe, WTDig]
  exact and_congr Iff.rfl ⟨fun h y => h (fun _ => y), fun h i => h (i 0)⟩

@[simp]
theorem realize_lastDigF (x : α) : (lastDigF x).Realize v ↔ LastDig (tsysOf A) (v x) := by
  simp only [lastDigF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    realize_rel2F, realize_rel1F, Sum.elim_inl, Sum.elim_inr]
  unfold LastDig
  simp only [tsysOf, WTLe, WTDig]
  exact and_congr Iff.rfl ⟨fun h y => h (fun _ => y), fun h i => h (i 0)⟩

@[simp]
theorem realize_consecDigF (x y : α) :
    (consecDigF x y).Realize v ↔ ConsecDig (tsysOf A) (v x) (v y) := by
  simp only [consecDigF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, Formula.realize_sup, realize_rel2F, realize_rel1F, realize_eqF,
    Sum.elim_inl, Sum.elim_inr]
  unfold ConsecDig
  simp only [tsysOf, WTLe, WTDig, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  exact ⟨fun h z => h (fun _ => z), fun h i => h (i 0)⟩

@[simp]
theorem realize_noDigF : (noDigF (α := α)).Realize v ↔ NoDig (tsysOf A) := by
  simp only [noDigF, Formula.realize_iAlls, Formula.realize_not, realize_rel1F, Sum.elim_inr]
  unfold NoDig
  simp only [tsysOf, WTDig]
  exact ⟨fun h y => h (fun _ => y), fun h i => h (i 0)⟩

@[simp]
theorem realize_linF : (linF (α := α)).Realize v ↔ IsLinOrd (WTLe (A := A)) := by
  simp only [linF, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_sup, realize_rel2F, realize_eqF, Sum.elim_inr]
  unfold IsLinOrd
  simp only [WTLe]
  constructor
  · intro h
    refine ⟨fun a => (h ![a, a, a]).1.1.1, fun a b c hab hbc => (h ![a, b, c]).1.1.2 hab hbc,
      fun a b hab hba => (h ![a, b, a]).1.2 hab hba, fun a b => (h ![a, b, a]).2⟩
  · rintro ⟨h1, h2, h3, h4⟩ i
    exact ⟨⟨⟨h1 _, h2 _ _ _⟩, h3 _ _⟩, h4 _ _⟩

end Formulas

/-! ## The condition language -/

/-- Conditions on `n` elements of a wide-tile instance. -/
inductive Cond (n : ℕ) where
  | tt
  | ff
  | and (a b : Cond n)
  | or (a b : Cond n)
  | not (a : Cond n)
  | isMin (i : Fin n)
  | eq (i j : Fin n)
  | lt (i j : Fin n)
  | r1 (r : Language.wtile.Relations 1) (i : Fin n)
  | r2 (r : Language.wtile.Relations 2) (i j : Fin n)
  | hasFirst (i : Fin n)
  | segOK (i : Fin n)
  | violOne (i : Fin n)
  | firstDig (i : Fin n)
  | lastDig (i : Fin n)
  | consecDig (i j : Fin n)
  | noDig
  | lin

namespace Cond

variable {n : ℕ} {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- The meaning of a condition. -/
def eval : Cond n → (Fin n → A) → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .and a b, v => a.eval v ∧ b.eval v
  | .or a b, v => a.eval v ∨ b.eval v
  | .not a, v => ¬a.eval v
  | .isMin i, v => ∀ a, v i ≤ a
  | .eq i j, v => v i = v j
  | .lt i j, v => v i < v j
  | .r1 r i, v => RelMap r ![v i]
  | .r2 r i j, v => RelMap r ![v i, v j]
  | .hasFirst i, v => (tsysOf A).hasFirst (v i)
  | .segOK i, v => VM.segOK (tsysOf A) (v i)
  | .violOne i, v => VM.violOne (tsysOf A) (v i)
  | .firstDig i, v => FirstDig (tsysOf A) (v i)
  | .lastDig i, v => LastDig (tsysOf A) (v i)
  | .consecDig i j, v => ConsecDig (tsysOf A) (v i) (v j)
  | .noDig, _ => NoDig (tsysOf A)
  | .lin, _ => IsLinOrd (WTLe (A := A))

/-- The formula of a condition, on the coordinates `(i, 0)`. -/
noncomputable def toF : Cond n → WL.Formula (Fin n × Fin 1)
  | .tt => ⊤
  | .ff => ⊥
  | .and a b => a.toF ⊓ b.toF
  | .or a b => a.toF ⊔ b.toF
  | .not a => ∼a.toF
  | .isMin i => minF (i, 0)
  | .eq i j => eqF (i, 0) (j, 0)
  | .lt i j => ltF (i, 0) (j, 0)
  | .r1 r i => rel1F r (i, 0)
  | .r2 r i j => rel2F r (i, 0) (j, 0)
  | .hasFirst i => hasFirstF (i, 0)
  | .segOK i => segOKF (i, 0)
  | .violOne i => violOneF (i, 0)
  | .firstDig i => firstDigF (i, 0)
  | .lastDig i => lastDigF (i, 0)
  | .consecDig i j => consecDigF (i, 0) (j, 0)
  | .noDig => noDigF
  | .lin => linF

theorem realize_toF (c : Cond n) (w : Fin n × Fin 1 → A) :
    c.toF.Realize w ↔ c.eval fun i => w (i, 0) := by
  induction c with
  | tt => simp [toF, eval]
  | ff => simp [toF, eval]
  | and a b iha ihb => simp [toF, eval, iha, ihb]
  | or a b iha ihb => simp [toF, eval, iha, ihb]
  | not a iha => simp [toF, eval, iha]
  | isMin i => simp [toF, eval]
  | eq i j => simp [toF, eval]
  | lt i j => simp [toF, eval]
  | r1 r i => simp [toF, eval]
  | r2 r i j => simp [toF, eval]
  | hasFirst i =>
    simp only [toF, eval, realize_hasFirstF, TSys.hasFirst, tsysOf]
  | segOK i => simp [toF, eval]
  | violOne i => simp [toF, eval]
  | firstDig i => simp [toF, eval]
  | lastDig i => simp [toF, eval]
  | consecDig i j => simp [toF, eval]
  | noDig => simp [toF, eval]
  | lin => simp [toF, eval]

/-- The disjunction of a list of conditions. -/
def anyOf (l : List (Cond n)) : Cond n := l.foldr .or .ff

theorem eval_anyOf (l : List (Cond n)) (v : Fin n → A) :
    (anyOf l).eval v ↔ ∃ c ∈ l, c.eval v := by
  induction l with
  | nil => simp [anyOf, eval]
  | cons c l ih =>
    simp only [anyOf, List.foldr_cons] at ih ⊢
    simp only [eval, ih, List.mem_cons, exists_eq_or_imp]

/-- The bit of `e` in the segment cut by `x`. -/
def segBitC (x e : Fin n) (γ : Bool) : Cond n :=
  if γ then .and (.r2 wtLe e x) (.hasFirst e) else .not (.and (.r2 wtLe e x) (.hasFirst e))

theorem eval_segBitC (x e : Fin n) (γ : Bool) (v : Fin n → A) :
    (segBitC x e γ).eval v ↔ VM.segBit (tsysOf A) (v x) (v e) γ := by
  unfold segBitC VM.segBit
  cases γ <;> simp [eval, tsysOf, WTLe]

end Cond

end VM
