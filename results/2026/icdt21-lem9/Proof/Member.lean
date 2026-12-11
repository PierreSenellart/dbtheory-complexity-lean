import Proof.Kernel

/-!
# Membership in coNP

`wellFormed ⊓ problem` is defined by the universal second-order sentence
`∀ cnt tr ord gm, wfSentence ∧ kKernel`.
-/

namespace CcqProof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- The first-order kernel of the `Π₁` sentence. -/
noncomputable def kSentence : ccqSOLang.Sentence :=
  (LHom.sumInl.onSentence wfSentence : ccqSOLang.Sentence) ⊓ kKernel

/-- The assignment of given relations to the block. -/
def mkAssign {A : Type} (Cnt : A → A → Prop) (T : A → A → A → A → Prop)
    (Ord : A → A → A → A → A → A → A → A → Prop) (G : A → A → Prop) :
    ccqBlock.Assignment A := fun i =>
  match i with
  | .cnt => fun w => Cnt (w ⟨0, by decide⟩) (w ⟨1, by decide⟩)
  | .tr => fun w => T (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) (w ⟨2, by decide⟩) (w ⟨3, by decide⟩)
  | .ord => fun w => Ord (w ⟨0, by decide⟩) (w ⟨1, by decide⟩) (w ⟨2, by decide⟩)
      (w ⟨3, by decide⟩) (w ⟨4, by decide⟩) (w ⟨5, by decide⟩) (w ⟨6, by decide⟩)
      (w ⟨7, by decide⟩)
  | .gm => fun w => G (w ⟨0, by decide⟩) (w ⟨1, by decide⟩)

theorem realize_kSentence {A : Type} [L.Structure A] (ρ : ccqBlock.Assignment A) :
    (letI := ccqBlock.structure ρ; Sentence.Realize (L := ccqSOLang) (M := A) kSentence) ↔
      WF A ∧ (letI := ccqBlock.structure ρ; KSem (A := A) RCnt RT ROrd RG) := by
  let _ := ccqBlock.structure ρ
  change Formula.Realize (kSentence : ccqSOLang.Sentence) default ↔ _
  rw [kSentence, Formula.realize_inf]
  refine and_congr ?_ realize_kKernel
  rw [← realize_wfSentence]
  exact LHom.sumInl.realize_onSentence A wfSentence

theorem ksem_mkAssign {A : Type} [L.Structure A] (Cnt : A → A → Prop)
    (T : A → A → A → A → Prop) (Ord : A → A → A → A → A → A → A → A → Prop)
    (G : A → A → Prop) :
    (letI := ccqBlock.structure (mkAssign Cnt T Ord G); KSem (A := A) RCnt RT ROrd RG) ↔
      KSem Cnt T Ord G := Iff.rfl

/-- **Membership**: the problem is `Π₁`-definable, i.e. in coNP. -/
theorem mem_coNP : (wellFormed ⊓ problem) ∈ coNP := by
  show PiSODefinable 1 (wellFormed ⊓ problem)
  refine ⟨[ccqBlock], rfl, kSentence, ?_⟩
  intro A _ _ _
  change (A ⊨ wfSentence ∧ (Spec.read A).IsYes) ↔
    ∀ ρ : ccqBlock.Assignment A,
      (letI := ccqBlock.structure ρ; Sentence.Realize (L := ccqSOLang) (M := A) kSentence)
  simp only [realize_kSentence, realize_wfSentence]
  constructor
  · rintro ⟨hw, hy⟩ ρ
    exact ⟨hw, (ksem_iff hw).mpr hy _ _ _ _⟩
  · intro h
    have hw := (h (mkAssign (fun _ _ => True) (fun _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ => True) (fun _ _ => True))).1
    refine ⟨hw, (ksem_iff hw).mp fun Cnt T Ord G => ?_⟩
    exact (ksem_mkAssign Cnt T Ord G).mp (h (mkAssign Cnt T Ord G)).2

end CcqProof
