import DescriptiveComplexity.Problems.Wide.Corridor

/-! # A small condition language over wide tile systems

Conditions are evaluated in a wide tile system carrying an extra linear order (the ambient order of
an ordered reduction), and translated into first-order formulas of `wtile.sum order` with the same
meaning. -/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- Conditions with free variables in `α`. -/
inductive Cond (α : Type) : Type
  | tru | fal
  | and (p q : Cond α) | or (p q : Cond α) | not (p : Cond α)
  | eq (a b : α)
  | aLe (a b : α)
  | amin (a : α)
  | wle (a b : α)
  | wsucc (a b : α)
  | wfirst (a : α)
  | wlast (a : α)
  | dig (a : α) | tile (a : α) | acc (a : α)
  | horiz (a b : α) | vert (a b : α) | wtf (a b : α)
  | has (a : α) | base (a : α) | start (a : α) | edgeL (a : α) | edgeR (a : α)
  | lin

namespace Cond

variable {α β : Type}

/-- Renaming of variables. -/
def map (f : α → β) : Cond α → Cond β
  | tru => tru | fal => fal
  | and p q => and (p.map f) (q.map f) | or p q => or (p.map f) (q.map f) | not p => not (p.map f)
  | eq a b => eq (f a) (f b) | aLe a b => aLe (f a) (f b) | amin a => amin (f a)
  | wle a b => wle (f a) (f b) | wsucc a b => wsucc (f a) (f b)
  | wfirst a => wfirst (f a) | wlast a => wlast (f a)
  | dig a => dig (f a) | tile a => tile (f a) | acc a => acc (f a)
  | horiz a b => horiz (f a) (f b) | vert a b => vert (f a) (f b) | wtf a b => wtf (f a) (f b)
  | has a => has (f a) | base a => base (f a) | start a => start (f a)
  | edgeL a => edgeL (f a) | edgeR a => edgeR (f a)
  | lin => lin

section Eval

variable {B : Type} [Language.wtile.Structure B] [LE B]

/-- The successor along the instance's own order. -/
def WSucc (x y : B) : Prop :=
  WTLe x y ∧ x ≠ y ∧ ∀ z, WTLe x z → WTLe z y → z = x ∨ z = y

/-- Evaluation. -/
def eval (σ : α → B) : Cond α → Prop
  | tru => True | fal => False
  | and p q => p.eval σ ∧ q.eval σ | or p q => p.eval σ ∨ q.eval σ | not p => ¬ p.eval σ
  | eq a b => σ a = σ b
  | aLe a b => σ a ≤ σ b
  | amin a => ∀ z, σ a ≤ z
  | wle a b => WTLe (σ a) (σ b)
  | wsucc a b => WSucc (σ a) (σ b)
  | wfirst a => ∀ z, WTLe (σ a) z
  | wlast a => ∀ z, WTLe z (σ a)
  | dig a => WTDig (σ a) | tile a => WTTile (σ a) | acc a => WTAcc (σ a)
  | horiz a b => WTHoriz (σ a) (σ b) | vert a b => WTVert (σ a) (σ b)
  | wtf a b => WTFirst (σ a) (σ b)
  | has a => WTHasFirst (σ a) | base a => WTBase (σ a) | start a => WTStart (σ a)
  | edgeL a => WTEdgeL (σ a) | edgeR a => WTEdgeR (σ a)
  | lin => IsLinOrd (WTLe (A := B))

@[simp] theorem eval_tru (σ : α → B) : (tru : Cond α).eval σ ↔ True := Iff.rfl
@[simp] theorem eval_fal (σ : α → B) : (fal : Cond α).eval σ ↔ False := Iff.rfl
@[simp] theorem eval_and (σ : α → B) (p q : Cond α) : (and p q).eval σ ↔ p.eval σ ∧ q.eval σ :=
  Iff.rfl
@[simp] theorem eval_or (σ : α → B) (p q : Cond α) : (or p q).eval σ ↔ p.eval σ ∨ q.eval σ :=
  Iff.rfl
@[simp] theorem eval_not (σ : α → B) (p : Cond α) : (not p).eval σ ↔ ¬ p.eval σ := Iff.rfl
@[simp] theorem eval_eq (σ : α → B) (a b : α) : (eq a b).eval σ ↔ σ a = σ b := Iff.rfl
@[simp] theorem eval_aLe (σ : α → B) (a b : α) : (aLe a b).eval σ ↔ σ a ≤ σ b := Iff.rfl
@[simp] theorem eval_amin (σ : α → B) (a : α) : (amin a).eval σ ↔ ∀ z, σ a ≤ z := Iff.rfl
@[simp] theorem eval_wle (σ : α → B) (a b : α) : (wle a b).eval σ ↔ WTLe (σ a) (σ b) := Iff.rfl
@[simp] theorem eval_wsucc (σ : α → B) (a b : α) : (wsucc a b).eval σ ↔ WSucc (σ a) (σ b) :=
  Iff.rfl
@[simp] theorem eval_wfirst (σ : α → B) (a : α) : (wfirst a).eval σ ↔ ∀ z, WTLe (σ a) z := Iff.rfl
@[simp] theorem eval_wlast (σ : α → B) (a : α) : (wlast a).eval σ ↔ ∀ z, WTLe z (σ a) := Iff.rfl
@[simp] theorem eval_dig (σ : α → B) (a : α) : (dig a).eval σ ↔ WTDig (σ a) := Iff.rfl
@[simp] theorem eval_tile (σ : α → B) (a : α) : (tile a).eval σ ↔ WTTile (σ a) := Iff.rfl
@[simp] theorem eval_acc (σ : α → B) (a : α) : (acc a).eval σ ↔ WTAcc (σ a) := Iff.rfl
@[simp] theorem eval_horiz (σ : α → B) (a b : α) :
    (horiz a b).eval σ ↔ WTHoriz (σ a) (σ b) := Iff.rfl
@[simp] theorem eval_vert (σ : α → B) (a b : α) : (vert a b).eval σ ↔ WTVert (σ a) (σ b) :=
  Iff.rfl
@[simp] theorem eval_wtf (σ : α → B) (a b : α) : (wtf a b).eval σ ↔ WTFirst (σ a) (σ b) :=
  Iff.rfl
@[simp] theorem eval_has (σ : α → B) (a : α) : (has a).eval σ ↔ WTHasFirst (σ a) := Iff.rfl
@[simp] theorem eval_base (σ : α → B) (a : α) : (base a).eval σ ↔ WTBase (σ a) := Iff.rfl
@[simp] theorem eval_start (σ : α → B) (a : α) : (start a).eval σ ↔ WTStart (σ a) := Iff.rfl
@[simp] theorem eval_edgeL (σ : α → B) (a : α) : (edgeL a).eval σ ↔ WTEdgeL (σ a) := Iff.rfl
@[simp] theorem eval_edgeR (σ : α → B) (a : α) : (edgeR a).eval σ ↔ WTEdgeR (σ a) := Iff.rfl
@[simp] theorem eval_lin (σ : α → B) : (lin : Cond α).eval σ ↔ IsLinOrd (WTLe (A := B)) := Iff.rfl

@[simp] theorem eval_map (f : α → β) (σ : β → B) (p : Cond α) :
    (p.map f).eval σ ↔ p.eval (σ ∘ f) := by
  induction p <;> simp_all [map, eval]

end Eval

/-! ### Translation into first-order formulas -/

/-- The input vocabulary of an ordered reduction from wide tile systems. -/
abbrev LIn : FirstOrder.Language := Language.wtile.sum Language.order

/-- A unary atom. -/
def atom₁ (r : Language.wtile.Relations 1) (a : α) : LIn.Formula α :=
  Relations.formula₁ (LHom.sumInl.onRelation r) (Term.var a)

/-- A binary atom. -/
def atom₂ (r : Language.wtile.Relations 2) (a b : α) : LIn.Formula α :=
  Relations.formula₂ (LHom.sumInl.onRelation r) (Term.var a) (Term.var b)

/-- Translation. -/
noncomputable def toFormula : Cond α → LIn.Formula α
  | tru => ⊤ | fal => ⊥
  | and p q => p.toFormula ⊓ q.toFormula | or p q => p.toFormula ⊔ q.toFormula
  | not p => ∼ p.toFormula
  | eq a b => Term.equal (Term.var a) (Term.var b)
  | aLe a b => DescriptiveComplexity.leF a b
  | amin a => Formula.iAlls (Fin 1) (DescriptiveComplexity.leF (Sum.inl a) (Sum.inr 0))
  | wle a b => atom₂ wtLe a b
  | wsucc a b => atom₂ wtLe a b ⊓ ∼ (Term.equal (Term.var a) (Term.var b)) ⊓
      Formula.iAlls (Fin 1) (atom₂ wtLe (Sum.inl a) (Sum.inr 0) ⟹
        (atom₂ wtLe (Sum.inr 0) (Sum.inl b) ⟹
          (Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl a)) ⊔
            Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl b)))))
  | wfirst a => Formula.iAlls (Fin 1) (atom₂ wtLe (Sum.inl a) (Sum.inr 0))
  | wlast a => Formula.iAlls (Fin 1) (atom₂ wtLe (Sum.inr 0) (Sum.inl a))
  | dig a => atom₁ wtDig a | tile a => atom₁ wtTile a | acc a => atom₁ wtAcc a
  | horiz a b => atom₂ wtHoriz a b | vert a b => atom₂ wtVert a b | wtf a b => atom₂ wtFirst a b
  | has a => Formula.iExs (Fin 1) (atom₂ wtFirst (Sum.inl a) (Sum.inr 0))
  | base a => atom₁ wtBase a | start a => atom₁ wtStart a
  | edgeL a => atom₁ wtEdgeL a | edgeR a => atom₁ wtEdgeR a
  | lin => Formula.iAlls (Fin 3)
      (atom₂ wtLe (Sum.inr 0) (Sum.inr 0) ⊓
        (atom₂ wtLe (Sum.inr 0) (Sum.inr 1) ⟹ (atom₂ wtLe (Sum.inr 1) (Sum.inr 2) ⟹
          atom₂ wtLe (Sum.inr 0) (Sum.inr 2))) ⊓
        (atom₂ wtLe (Sum.inr 0) (Sum.inr 1) ⟹ (atom₂ wtLe (Sum.inr 1) (Sum.inr 0) ⟹
          Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))) ⊓
        (atom₂ wtLe (Sum.inr 0) (Sum.inr 1) ⊔ atom₂ wtLe (Sum.inr 1) (Sum.inr 0)))

section Realize

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B]

theorem realize_atom₁ (r : Language.wtile.Relations 1) (a : α) (σ : α → B) :
    (atom₁ r a).Realize σ ↔ RelMap r ![σ a] := by
  unfold atom₁
  rw [Formula.realize_rel₁]
  simp

theorem realize_atom₂ (r : Language.wtile.Relations 2) (a b : α) (σ : α → B) :
    (atom₂ r a b).Realize σ ↔ RelMap r ![σ a, σ b] := by
  unfold atom₂
  rw [Formula.realize_rel₂]
  simp

theorem realize_toFormula (σ : α → B) (p : Cond α) : p.toFormula.Realize σ ↔ p.eval σ := by
  induction p with
  | tru => simp [toFormula]
  | fal => simp [toFormula]
  | and p q hp hq => simp [toFormula, hp, hq]
  | or p q hp hq => simp [toFormula, hp, hq]
  | not p hp => simp [toFormula, hp]
  | eq a b => simp [toFormula]
  | aLe a b => simp [toFormula, realize_leF]
  | amin a =>
    simp only [toFormula, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr, eval]
    exact ⟨fun h z => h fun _ => z, fun h i => h (i 0)⟩
  | wle a b => simp [toFormula, realize_atom₂, eval, WTLe]
  | wsucc a b =>
    simp only [toFormula, Formula.realize_inf, Formula.realize_not, Formula.realize_iAlls,
      Formula.realize_imp, Formula.realize_sup, Formula.realize_equal, Term.realize_var,
      realize_atom₂, Sum.elim_inl, Sum.elim_inr, eval, WSucc, WTLe]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun z hz1 hz2 => h3 (fun _ => z) hz1 hz2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun i hz1 hz2 => h3 (i 0) hz1 hz2⟩
  | wfirst a =>
    simp only [toFormula, Formula.realize_iAlls, realize_atom₂, Sum.elim_inl, Sum.elim_inr, eval,
      WTLe]
    exact ⟨fun h z => h fun _ => z, fun h i => h (i 0)⟩
  | wlast a =>
    simp only [toFormula, Formula.realize_iAlls, realize_atom₂, Sum.elim_inl, Sum.elim_inr, eval,
      WTLe]
    exact ⟨fun h z => h fun _ => z, fun h i => h (i 0)⟩
  | dig a => simp [toFormula, realize_atom₁, eval, WTDig]
  | tile a => simp [toFormula, realize_atom₁, eval, WTTile]
  | acc a => simp [toFormula, realize_atom₁, eval, WTAcc]
  | horiz a b => simp [toFormula, realize_atom₂, eval, WTHoriz]
  | vert a b => simp [toFormula, realize_atom₂, eval, WTVert]
  | wtf a b => simp [toFormula, realize_atom₂, eval, WTFirst]
  | has a =>
    simp only [toFormula, Formula.realize_iExs, realize_atom₂, Sum.elim_inl, Sum.elim_inr, eval,
      WTHasFirst, WTFirst]
    exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨t, h⟩ => ⟨fun _ => t, h⟩⟩
  | base a => simp [toFormula, realize_atom₁, eval, WTBase]
  | start a => simp [toFormula, realize_atom₁, eval, WTStart]
  | edgeL a => simp [toFormula, realize_atom₁, eval, WTEdgeL]
  | edgeR a => simp [toFormula, realize_atom₁, eval, WTEdgeR]
  | lin =>
    simp only [toFormula, Formula.realize_iAlls, Formula.realize_inf, Formula.realize_imp,
      Formula.realize_sup, Formula.realize_equal, Term.realize_var, realize_atom₂, Sum.elim_inr,
      eval, IsLinOrd]
    constructor
    · intro h
      refine ⟨fun a => (h fun _ => a).1.1.1, fun a b c hab hbc => ?_, fun a b hab hba => ?_,
        fun a b => ?_⟩
      · exact (h ![a, b, c]).1.1.2 hab hbc
      · exact (h ![a, b, a]).1.2 hab hba
      · exact (h ![a, b, a]).2
    · rintro ⟨h1, h2, h3, h4⟩ i
      exact ⟨⟨⟨h1 _, h2 _ _ _⟩, h3 _ _⟩, h4 _ _⟩

end Realize

end Cond

end Proof
