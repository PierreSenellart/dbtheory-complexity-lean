import Proof.Interp

/-!
# The reduction and the main theorem
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

theorem red_correct (A : Type) [Language.finsat.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : FINSAT A ↔ (Spec.wellFormed ⊓ Spec.problem)ᶜ (interp.MapRel A) := by
  have e := isoOut A
  have hwf : Spec.wellFormed (interp.MapRel A) :=
    (Spec.wellFormed.iso_invariant e).mpr (Spec.realize_wfSentence.mpr out_wf)
  have hp : Spec.problem (interp.MapRel A) ↔ ¬ FinSatOn A := by
    rw [Spec.problem.iso_invariant e]
    have : Fintype A := Fintype.ofFinite A
    exact holds_out_iff
  change FinSatOn A ↔ ¬ (Spec.wellFormed (interp.MapRel A) ∧ Spec.problem (interp.MapRel A))
  rw [hp]
  tauto

/-- **The reduction**: FINSAT reduces to the complement of the containment problem. -/
noncomputable def finsatRed : FINSAT ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem)ᶜ where
  Tag := OT
  dim := 10
  toRelInterpretation := interp
  dom_nonempty A _ _ _ _ := ⟨.big, fun _ => amin A, (interp_dom A (.big, _)).mpr rfl⟩
  correct A _ _ _ _ := red_correct A

/-- Complementing a relativized ordered reduction. -/
def relCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational]
    {P : DecisionProblem L} {Q : DecisionProblem L'} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

end Proof
