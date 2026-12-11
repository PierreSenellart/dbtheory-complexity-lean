import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Proposition 9: MinNodeMaxFlow is NP-complete

* Membership (`MFProof.mem_NP`): an existential second-order certificate guessing an
  integral maximum flow in binary, ripple-carry sums checking conservation, a cut checking
  maximality by complementary slackness, and an injection of the active vertices into the
  marked set. That such a certificate exists for every yes-instance is the integrality
  argument of `Proof/Flow.lean` (Ford–Fulkerson on the network restricted to the support of
  a given maximum flow).
* Hardness: the paper's reduction from Vertex Cover (Appendix B), as an ordered
  first-order reduction (`MFProof.vcReduction`).
-/

open DescriptiveComplexity MFProof

namespace MFProof

/-- **The reduction from Vertex Cover** (Appendix B of the paper). -/
noncomputable def vcReduction : VertexCover ≤ᶠᵒ[≤] Spec.problem where
  Tag := VT
  dim := 2
  toInterpretation := mfInterp
  correct := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
    have key := cover_iff_yes (A := A) hm
    exact ⟨fun h => ⟨FOInterpretation.map_finite _ _, key.mp h.2⟩,
      fun h => ⟨‹Finite A›, key.mpr h.2⟩⟩

/-- The reduction lands in well-formed instances. -/
noncomputable def vcReductionWF : VertexCover ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) :=
  vcReduction.withInvariant Spec.wellFormed fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ : ∃ m : A, ∀ a : A, m ≤ a := Finite.exists_min id
    exact Spec.wellFormed_iff.mpr (image_WF hm)

end MFProof

theorem main : MainStatement :=
  ⟨MFProof.mem_NP, NP.hard_of_orderedReduction vcReductionWF vertexCover_NP_hard⟩
