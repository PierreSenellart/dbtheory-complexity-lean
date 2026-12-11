import Proof.MemFormula

/-!
# Derived formulas for the kernel
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

variable {q : Param} {α β : Type}

/-- The least element. -/
noncomputable def isMinF (o : α) : (Lk q).Formula α := all1 (ordF (Sum.inl o) (Sum.inr ()))

/-- The greatest element. -/
noncomputable def isMaxF (o : α) : (Lk q).Formula α := all1 (ordF (Sum.inr ()) (Sum.inl o))

/-- The immediate successor. -/
noncomputable def succF (a a' : α) : (Lk q).Formula α :=
  ordF a a' ⊓ ∼(fEq a a') ⊓
    all1 ((ordF (Sum.inl a) (Sum.inr ())).imp ((ordF (Sum.inr ()) (Sum.inl a')).imp
      (fEq (Sum.inr ()) (Sum.inl a) ⊔ fEq (Sum.inr ()) (Sum.inl a'))))

/-- The least wide position. -/
noncomputable def minWF (a b : α) : (Lk q).Formula α := isMinF a ⊓ isMinF b

/-- The greatest wide position. -/
noncomputable def maxWF (a b : α) : (Lk q).Formula α := isMaxF a ⊓ isMaxF b

/-- The next wide position. -/
noncomputable def succWF (a b a' b' : α) : (Lk q).Formula α :=
  (fEq a a' ⊓ succF b b') ⊔ (succF a a' ⊓ isMaxF b ⊓ isMinF b')

/-- The majority of three formulas. -/
def majF (x y z : (Lk q).Formula α) : (Lk q).Formula α := (x ⊓ y) ⊔ ((x ⊓ z) ⊔ (y ⊓ z))

/-- A tuple of constants. -/
noncomputable def constTF {m : ℕ} (t : Fin m → α) : (Lk q).Formula α :=
  Formula.iInf fun i => ∼(posF (t i))

/-- A constant of the active domain. -/
noncomputable def domF (y : α) : (Lk q).Formula α :=
  Formula.iSup fun E : EI q => exT (ar q E.1)
    (constTF (fun i => Sum.inr i) ⊓ factF E (fun i => Sum.inr i) ⊓
      Formula.iSup fun i : Fin (ar q E.1) => fEq (Sum.inr i) (Sum.inl y))

/-- A formula with two position variables, instantiated. -/
def inst2 (X : (Lk q).Formula (α ⊕ Fin 2)) (inj : α → β) (a b : β) : (Lk q).Formula β :=
  X.relabel (Sum.elim inj ![a, b])

/-- `S` is the sum of `X` and `Y` with carries `C`. -/
noncomputable def rippleF (X Y S C : (Lk q).Formula (α ⊕ Fin 2)) : (Lk q).Formula α :=
  allT 2 ((inst2 S Sum.inl (Sum.inr 0) (Sum.inr 1)).iff ((inst2 X Sum.inl (Sum.inr 0) (Sum.inr 1)).iff
      ((inst2 Y Sum.inl (Sum.inr 0) (Sum.inr 1)).iff (inst2 C Sum.inl (Sum.inr 0) (Sum.inr 1))))) ⊓
    allT 4 ((succWF (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)).imp
      ((inst2 C Sum.inl (Sum.inr 2) (Sum.inr 3)).iff
        (majF (inst2 X Sum.inl (Sum.inr 0) (Sum.inr 1)) (inst2 Y Sum.inl (Sum.inr 0) (Sum.inr 1))
          (inst2 C Sum.inl (Sum.inr 0) (Sum.inr 1))))) ⊓
    allT 2 ((minWF (Sum.inr 0) (Sum.inr 1)).imp ∼(inst2 C Sum.inl (Sum.inr 0) (Sum.inr 1))) ⊓
    allT 2 ((maxWF (Sum.inr 0) (Sum.inr 1)).imp
      ∼(majF (inst2 X Sum.inl (Sum.inr 0) (Sum.inr 1)) (inst2 Y Sum.inl (Sum.inr 0) (Sum.inr 1))
        (inst2 C Sum.inl (Sum.inr 0) (Sum.inr 1))))

section Realize

variable {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A) (v : α → A)

theorem realize_isMinF (o : α) :
    @Formula.Realize _ A (expS ρ) _ (isMinF (q := q) o) v ↔ isMinO (GOrd ρ) (v o) := by
  rw [isMinF, realize_all1]
  simp only [realize_ordF, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem realize_isMaxF (o : α) :
    @Formula.Realize _ A (expS ρ) _ (isMaxF (q := q) o) v ↔ isMaxO (GOrd ρ) (v o) := by
  rw [isMaxF, realize_all1]
  simp only [realize_ordF, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem realize_succF (a a' : α) :
    @Formula.Realize _ A (expS ρ) _ (succF (q := q) a a') v ↔ succO (GOrd ρ) (v a) (v a') := by
  letI := expS ρ
  rw [succF, Formula.realize_inf, Formula.realize_inf, Formula.realize_not, realize_all1]
  simp only [Formula.realize_imp, Formula.realize_sup, realize_ordF, realize_fEq, Sum.elim_inl,
    Sum.elim_inr]
  unfold succO
  tauto

theorem realize_minWF (a b : α) :
    @Formula.Realize _ A (expS ρ) _ (minWF (q := q) a b) v ↔ minW (GOrd ρ) (v a, v b) := by
  letI := expS ρ
  rw [minWF, Formula.realize_inf, realize_isMinF, realize_isMinF]
  rfl

theorem realize_maxWF (a b : α) :
    @Formula.Realize _ A (expS ρ) _ (maxWF (q := q) a b) v ↔ maxW (GOrd ρ) (v a, v b) := by
  letI := expS ρ
  rw [maxWF, Formula.realize_inf, realize_isMaxF, realize_isMaxF]
  rfl

theorem realize_succWF (a b a' b' : α) :
    @Formula.Realize _ A (expS ρ) _ (succWF (q := q) a b a' b') v ↔
      succW (GOrd ρ) (v a, v b) (v a', v b') := by
  letI := expS ρ
  rw [succWF]
  simp only [Formula.realize_sup, Formula.realize_inf, realize_fEq, realize_succF,
    realize_isMaxF, realize_isMinF]
  unfold succW
  simp only [and_assoc]

theorem realize_majF (x y z : (Lk q).Formula α) :
    @Formula.Realize _ A (expS ρ) _ (majF x y z) v ↔
      maj (@Formula.Realize _ A (expS ρ) _ x v) (@Formula.Realize _ A (expS ρ) _ y v)
        (@Formula.Realize _ A (expS ρ) _ z v) := by
  letI := expS ρ
  rw [majF]
  simp only [Formula.realize_sup, Formula.realize_inf]
  rfl

theorem realize_constTF {m : ℕ} (t : Fin m → α) :
    @Formula.Realize _ A (expS ρ) _ (constTF (q := q) t) v ↔ ∀ i, ¬ Pos q (v (t i)) := by
  letI := expS ρ
  rw [constTF, Formula.realize_iInf]
  simp only [Formula.realize_not, realize_posF]

theorem realize_domF (y : α) :
    @Formula.Realize _ A (expS ρ) _ (domF (q := q) y) v ↔ Dom q (v y) := by
  letI := expS ρ
  rw [domF, Formula.realize_iSup]
  simp only [realize_exT, Formula.realize_inf, realize_constTF, realize_factF,
    Formula.realize_iSup, realize_fEq, Sum.elim_inl, Sum.elim_inr]
  unfold Dom
  simp only [and_assoc]

theorem realize_inst2 (X : (Lk q).Formula (β ⊕ Fin 2)) (inj : β → α) (a b : α) :
    @Formula.Realize _ A (expS ρ) _ (inst2 X inj a b) v ↔
      @Formula.Realize _ A (expS ρ) _ X (Sum.elim (fun x => v (inj x)) ![v a, v b]) := by
  letI := expS ρ
  rw [inst2, Formula.realize_relabel]
  congr! 1
  funext x
  rcases x with x | i
  · rfl
  · fin_cases i <;> rfl

/-- The predicate on wide positions defined by a formula with two position variables. -/
def wp (X : (Lk q).Formula (α ⊕ Fin 2)) : A × A → Prop :=
  fun w => @Formula.Realize _ A (expS ρ) _ X (Sum.elim v ![w.1, w.2])

theorem realize_rippleF (X Y S C : (Lk q).Formula (α ⊕ Fin 2)) :
    @Formula.Realize _ A (expS ρ) _ (rippleF X Y S C) v ↔
      Ripple (GOrd ρ) (wp ρ v X) (wp ρ v Y) (wp ρ v S) (wp ρ v C) := by
  letI := expS ρ
  rw [rippleF]
  simp only [Formula.realize_inf, realize_allT, Formula.realize_iff, Formula.realize_imp,
    Formula.realize_not, realize_inst2, realize_majF, realize_succWF, realize_minWF,
    realize_maxWF, Sum.elim_inl, Sum.elim_inr]
  unfold Ripple wp
  refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨fun w => ?_, fun w w' hs => ?_, fun w hm => ?_,
    fun w hm => ?_⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨fun x => ?_, fun x hs => ?_⟩, fun x hm => ?_⟩,
    fun x hm => ?_⟩⟩
  · exact h1 ![w.1, w.2]
  · exact h2 ![w.1, w.2, w'.1, w'.2] hs
  · exact h3 ![w.1, w.2] hm
  · exact h4 ![w.1, w.2] hm
  · exact h1 (x 0, x 1)
  · exact h2 (x 0, x 1) (x 2, x 3) hs
  · exact h3 (x 0, x 1) hm
  · exact h4 (x 0, x 1) hm

end Realize

end ProofDC.Mem
