import Proof.Hard.Main

/-!
# NP-hardness of `WhyMultiplicity_ALL[Q]` for the linear query of the lower bound
-/

set_option linter.unusedSectionVars false

namespace Proof.Hard

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- **The ordered first-order reduction from Exact Cover.** -/
noncomputable def ecToWhy (c : Case) : ExactCover ≤ᶠᵒ[≤] Spec.problem (param0 c) where
  Tag := HT
  dim := 2
  toInterpretation := ecInterp c
  correct := fun A _ _ _ _ => by
    let ν : BB c A → ℕ := fun x => ((Finite.equivFin (BB c A)) x : ℕ)
    have hν : Function.Injective ν := fun a b h =>
      (Finite.equivFin (BB c A)).injective (Fin.ext h)
    show HasExactCover A ↔ Spec.Holds (param0 c) (BB c A)
    rw [holds_iff_cover ν hν]
    rfl

/-- The reduction, into well-formed instances. -/
noncomputable def ecToWhy' (c : Case) :
    ExactCover ≤ᶠᵒ[≤] (Spec.wellFormed (param0 c) ⊓ Spec.problem (param0 c)) :=
  (ecToWhy c).withInvariant _ fun A _ _ _ _ => (Spec.realize_wfSentence _).mpr wf_BB

/-- **`WhyMultiplicity_ALL[Q]` is NP-hard for the linear query of the lower bound.** -/
theorem hard (c : Case) : NP.Hard (Spec.wellFormed (param0 c) ⊓ Spec.problem (param0 c)) :=
  NP.hard_of_orderedReduction (ecToWhy' c) exactCover_NP_hard

end Proof.Hard
