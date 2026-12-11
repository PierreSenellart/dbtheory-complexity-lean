import Proof.R2
import DescriptiveComplexity.Problems.Wide.TilingHard
import DescriptiveComplexity.RelComposition

/-!
# Hardness, from a reduction of the wide tiling to PHP
-/

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity

/-- Relativized ordered reductions complement. -/
def relCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational]
    {P : DecisionProblem L} {Q : DecisionProblem L'} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

/-- **Hardness**, given Reduction 1. -/
theorem hard_of (R1 : WideTiling ≤ᶠᵒ[≤] PHP) :
    coNEXPTIME.Hard (Spec.wellFormed ⊓ Spec.problem) := by
  have hH : NEXPTIME.Hard (Spec.wellFormed ⊓ Spec.problem)ᶜ :=
    NEXPTIME.hard_of_orderedReduction (R1.trans php_reduction) wideTiling_NEXPTIME_hard
  change CofinalHard (fun Q => NEXPTIME.Mem Qᶜ) _
  rw [cofinalHard_iff]
  intro L'' _ Q hQ
  have hH' : CofinalHard (fun Q => ExpDefinable NP Q) (Spec.wellFormed ⊓ Spec.problem)ᶜ := hH
  obtain ⟨g⟩ := (cofinalHard_iff _ _).mp hH' Qᶜ hQ
  have := relCompl g
  rw [DecisionProblem.compl_compl, DecisionProblem.compl_compl] at this
  exact ⟨this⟩

end Gen
