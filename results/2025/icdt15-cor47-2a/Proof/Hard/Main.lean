import Proof.Hard.Yes9

/-!
# Hardness, part 21: the reduction from the wide tiling, and NEXPTIME-hardness
-/

namespace HMain

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF HYes

set_option linter.unusedSectionVars false

/-- **The reduction**: wide tilings to ⪯^cod-generalization-verification. -/
noncomputable def reduction : WideTiling ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := OT
  dim := 4
  toRelInterpretation := I
  dom_nonempty := by
    intro A _ _ _ _
    have : Fintype A := Fintype.ofFinite A
    refine ⟨.idx .p0, fun _ => m0 A, (realize_domF (.idx .p0) id).mpr ⟨fun _ _ => m0_min, trivial⟩⟩
  correct := by
    intro A _ _ _ _
    have : Fintype A := Fintype.ofFinite A
    have : Finite (Out A) := RelFOInterpretation.mapRel_finite I A
    have : Nonempty (Out A) := ⟨xvE⟩
    rw [wideTiling_iff, ← sYes_iff_hom]
    show _ ↔ (wellFormed ⊓ problem) (Out A)
    rw [Char.holds_iff]
    exact ⟨fun h => ⟨wf_out, h⟩, fun h => h.2⟩

theorem hard : NEXPTIME.Hard (wellFormed ⊓ problem) :=
  NEXPTIME.hard_of_relOrderedReduction reduction wideTiling_NEXPTIME_hard

end HMain
