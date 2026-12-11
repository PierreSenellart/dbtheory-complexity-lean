import Spec
import Proof.Forward

/-!
# Proposition 17, case 1: NP-hardness

The paper reduces exact cover by 3-sets to the existence of a `(δ ≤ τ)`-repair: points are
the elements and the 3-sets, joined by unit edges, `Γ = {0, 3}`, one cell per element, and
`τ = 1`. We follow it from the library's 3-DIMENSIONAL MATCHING (X3C on three classes),
by an ordered first-order interpretation (`Proof.interp`): see `Proof/Interp.lean` for the
construction and `Proof/Backward.lean`, `Proof/Forward.lean` for the two directions.
-/

open FirstOrder Language DescriptiveComplexity

namespace Proof

/-- The paper's reduction, as an ordered first-order reduction from 3-dimensional matching
to the repair problem restricted to well-formed instances. -/
noncomputable def threeDimMatching_ordered_fo_reduction_repair :
    ThreeDimMatching ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := RT
  dim := 3
  toInterpretation := interp
  correct A _ _ _ _ := by
    change HasThreeDimMatching A ↔ Spec.wellFormed (interp.Map A) ∧ Spec.Holds (interp.Map A)
    rw [Spec.wellFormed_iff]
    constructor
    · rintro ⟨-, M, hM⟩
      exact ⟨wf_map, holds_of_matching hM⟩
    · rintro ⟨-, h⟩
      exact ⟨inferInstance, matching_of_holds h⟩

end Proof

theorem main : MainStatement :=
  NP.hard_of_orderedReduction Proof.threeDimMatching_ordered_fo_reduction_repair
    threeDimMatching_NP_hard
