import Proof.Member1

/-!
# The SO(TC) specification and its acceptance on word structures
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The lift of the two-copy vocabulary into the ordered one. -/
def lift₂ : L₂ →ᴸ (((Spec.L.sum Language.order).sum blk.lang).sum blk.lang) :=
  LHom.sumMap (blockOrderLift Spec.L blk) (LHom.id blk.lang)

/-- The specification. -/
noncomputable def spec : SOTCSpec Spec.L where
  B := blk
  step := lift₂.onSentence (fStep S₂c S₂n)
  src := (blockOrderLift Spec.L blk).onSentence
    ((LHom.sumInl : Spec.L →ᴸ L₁).onSentence wfSentence ⊓ fSrc S₁)
  tgt := (blockOrderLift Spec.L blk).onSentence (fTgt S₁)

section Expansion

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

theorem lift₁_exp (ρ : blk.Assignment A) :
    @LHom.IsExpansionOn _ _ (blockOrderLift Spec.L blk) A
      (blk.structure₁ (L := Spec.L) ρ) (blk.structure₁ (L := Spec.L.sum Language.order) ρ) := by
  letI := blk.structure₁ (L := Spec.L) ρ
  letI := blk.structure₁ (L := Spec.L.sum Language.order) ρ
  refine ⟨fun {n} f x => ?_, fun {n} r x => ?_⟩
  · cases f with
    | inl g => exact isEmptyElim g
    | inr g => exact isEmptyElim g
  · cases r with
    | inl s => rfl
    | inr s => rfl

theorem lift₂_exp (ρ σ : blk.Assignment A) :
    @LHom.IsExpansionOn _ _ lift₂ A
      (blk.structure₂ (L := Spec.L) ρ σ) (blk.structure₂ (L := Spec.L.sum Language.order) ρ σ) := by
  letI := blk.structure₂ (L := Spec.L) ρ σ
  letI := blk.structure₂ (L := Spec.L.sum Language.order) ρ σ
  refine ⟨fun {n} f x => ?_, fun {n} r x => ?_⟩
  · cases f with
    | inl g => cases g with
      | inl g => exact isEmptyElim g
      | inr g => exact isEmptyElim g
    | inr g => exact isEmptyElim g
  · cases r with
    | inl s => cases s with
      | inl s => rfl
      | inr s => rfl
    | inr s => rfl

theorem spec_isSrc (ρ : blk.Assignment A) :
    spec.IsSrc ρ ↔ (A ⊨ wfSentence) ∧
      @Formula.Realize L₁ A (blk.structure₁ (L := Spec.L) ρ) _ (fSrc S₁) default := by
  letI := blk.structure₁ (L := Spec.L) ρ
  letI := blk.structure₁ (L := Spec.L.sum Language.order) ρ
  haveI := lift₁_exp ρ
  unfold SOTCSpec.IsSrc spec
  rw [LHom.realize_onSentence]
  change Formula.Realize (_ ⊓ _) default ↔ _
  rw [Formula.realize_inf]
  apply and_congr _ Iff.rfl
  exact LHom.realize_onSentence (M := A) LHom.sumInl wfSentence

theorem spec_isTgt (ρ : blk.Assignment A) :
    spec.IsTgt ρ ↔ @Formula.Realize L₁ A (blk.structure₁ (L := Spec.L) ρ) _ (fTgt S₁) default := by
  letI := blk.structure₁ (L := Spec.L) ρ
  letI := blk.structure₁ (L := Spec.L.sum Language.order) ρ
  haveI := lift₁_exp ρ
  unfold SOTCSpec.IsTgt spec
  rw [LHom.realize_onSentence]
  rfl

theorem spec_step (ρ σ : blk.Assignment A) :
    spec.Step ρ σ ↔
      @Formula.Realize L₂ A (blk.structure₂ (L := Spec.L) ρ σ) _ (fStep S₂c S₂n) default := by
  letI := blk.structure₂ (L := Spec.L) ρ σ
  letI := blk.structure₂ (L := Spec.L.sum Language.order) ρ σ
  haveI := lift₂_exp ρ σ
  unfold SOTCSpec.Step spec
  rw [LHom.realize_onSentence]
  rfl

end Expansion

end FCD
