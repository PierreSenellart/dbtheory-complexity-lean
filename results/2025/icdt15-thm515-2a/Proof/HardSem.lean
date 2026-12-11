import Proof.CoreB

/-!
# The drawn instance answers the wide tiling, negated
-/

set_option linter.unusedSectionVars false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem exists_isM : ∃ m : A, IsM m := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  exact ⟨m, hm⟩

/-- **The semantic core of the hardness reduction.** -/
theorem out_iff : (Spec.wellFormed ⊓ Spec.problem) (OutT A) ↔ ¬ WideTiling A := by
  obtain ⟨m, hm⟩ := exists_isM (A := A)
  have hW := wf_out (A := A) hm
  rw [DecisionProblem.min_holds, Spec.wellFormed_iff, problem_iff_struct _ hW,
    noFit_out_iff hm]
  change _ ↔ ¬ ((wideTileData A).WellFormed ∧ (wideTileData A).Tileable)
  rw [wellFormed_iff_lin]
  constructor
  · rintro ⟨-, -, h⟩ ⟨hL, τ, ht⟩
    exact h ⟨hL, _, phom_of_tiling hL hm ht⟩
  · intro h
    refine ⟨hW, structWF_out hm, ?_⟩
    rintro ⟨hL, g, hg⟩
    exact h ⟨hL, tileable_of_phom hm g hg hL⟩

end Proof
