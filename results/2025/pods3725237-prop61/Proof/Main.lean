import Proof.InterpHolds
import Proof.Core
import DescriptiveComplexity.Problems.Wide.CorridorHard
import DescriptiveComplexity.Exponential.Inclusions

/-! # Assembling the reduction -/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- Complementing a relativized reduction. -/
def relCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational]
    {P : DecisionProblem L} {Q : DecisionProblem L'} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

/-- **The reduction** from the complement of the wide corridor. -/
noncomputable def reduction : WideCorridorᶜ ≤ʳᶠᵒ[≤] (Spec.wellFormed 8 ⊓ Spec.problem 8) where
  Tag := OutTag
  dim := 5
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => ⟨.top, fun _ => m0 A, by
    rw [dom_iff]; simp [domCond, amin_iff]⟩
  correct := fun A _ _ _ _ => by
    show ¬ WideCorridor A ↔ (Out A ⊨ Spec.wfSentence 8) ∧ Spec.Holds (Out A) 8
    rw [holds_out, core_iff]
    exact ⟨fun h => ⟨out_wf 8, h⟩, fun h => h.2⟩

theorem wideCorridor_compl_hard : EXPSPACE.Hard (WideCorridorᶜ) := by
  refine EXPSPACE_hard_of_sopfpDefinable _ fun Q hQ => ?_
  obtain ⟨r⟩ := (cofinalHard_iff _ WideCorridor).mp wideCorridor_EXPSPACE_hard Qᶜ hQ.compl
  have := relCompl r
  rw [DecisionProblem.compl_compl] at this
  exact ⟨this⟩

end Proof

theorem main_aux : MainStatement :=
  ⟨8, DescriptiveComplexity.EXPSPACE.hard_of_relOrderedReduction Proof.reduction
    Proof.wideCorridor_compl_hard⟩
