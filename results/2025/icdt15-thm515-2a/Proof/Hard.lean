import Proof.Interp2

/-!
# coNEXPTIME-hardness

The wide tiling, NEXPTIME-complete in the library, reduces to the complement of the problem
(the reduction of [CD15] in the paper's proof: tiling exists iff no CQ fits), so the
problem is coNEXPTIME-hard.
-/

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

instance : Nonempty BT := ⟨.hd⟩

/-- **The reduction**: a wide tile system to the annotated Boolean CQ with one positive
example per digit, a unit example, and the negative example of the tiles. -/
noncomputable def tiling_red : WideTiling ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem)ᶜ where
  Tag := OTag
  dim := 8
  toInterpretation := outInterp
  correct := fun A _ _ _ _ => by
    change WideTiling A ↔ ¬ (Spec.wellFormed ⊓ Spec.problem) (outInterp.Map A)
    rw [(Spec.wellFormed ⊓ Spec.problem).iso_invariant (outEquiv A), out_iff, not_not]

/-- Relativized reductions complement. -/
def relCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational]
    {P : DecisionProblem L} {Q : DecisionProblem L'} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

/-- **coNEXPTIME-hardness.** -/
theorem hard : coNEXPTIME.Hard (Spec.wellFormed ⊓ Spec.problem) := by
  show CofinalHard _ _
  rw [cofinalHard_iff]
  intro L'' _ Q hQ
  obtain ⟨f⟩ := (cofinalHard_iff _ WideTiling).mp wideTiling_NEXPTIME_hard Qᶜ hQ
  have g := relCompl (f.trans tiling_red.toRel)
  rw [DecisionProblem.compl_compl, DecisionProblem.compl_compl] at g
  exact ⟨g⟩

end Proof
