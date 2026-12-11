import Proof.Iso
import DescriptiveComplexity.Computability.PcpComplete

/-!
# The reduction from Post's correspondence problem, and the main theorem
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity DescriptiveComplexity.Pcp

namespace Proof

/-- **`PCP` reduces to the complement of effective safety.** -/
noncomputable def red : PCP ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem)ᶜ where
  Tag := Tg
  dim := 3
  toRelInterpretation := interp
  dom_nonempty A _ _ _ _ := by
    letI := Fintype.ofFinite A
    exact ⟨.bt 0, fun _ => amin A, (dom_iff (.bt 0) _).mpr rfl⟩
  correct A _ _ _ _ := by
    letI := Fintype.ofFinite A
    obtain ⟨e⟩ := iso_A (A := A)
    show PcpOn A ↔ ¬(Spec.wellFormed ⊓ Spec.problem) (interp.MapRel A)
    rw [(Spec.wellFormed ⊓ Spec.problem).iso_invariant e, ← Spec.faithful (xA A),
      isYes_instOf vl vl_inj (lits A) mem_lits, not_not]

/-- Complementing a relativized reduction. -/
def relCompl {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational] {P : DecisionProblem L}
    {Q : DecisionProblem L'} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

end Proof
