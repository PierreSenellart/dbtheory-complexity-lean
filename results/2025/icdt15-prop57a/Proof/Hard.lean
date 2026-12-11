import Proof.HardRead
import DescriptiveComplexity.Problems.SatUnsat.Hardness

/-!
# DP-hardness of the edit-distance bound problem

An ordered first-order reduction from SAT-UNSAT.
-/

open Problem FirstOrder Language Structure DescriptiveComplexity Spec

namespace EDHard

/-- The reduction from SAT-UNSAT. -/
noncomputable def reduction : SATUNSAT ≤ᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := Tg
  dim := 2
  toInterpretation := interp
  correct A _ _ _ _ := by
    have : Fintype A := Fintype.ofFinite A
    change _ ↔ (wellFormed ⊓ problem) (M A)
    rw [DecisionProblem.min_holds]
    change SatSide A true ∧ ¬SatSide A false ↔ _
    constructor
    · intro h
      obtain ⟨x, hx⟩ := exists_reads (M A) wf_M
      exact ⟨(wellFormed_iff _).mpr wf_M, x, hx, (isYes_iff_of_reads hx).mpr h⟩
    · rintro ⟨-, x, hx, hy⟩
      exact (isYes_iff_of_reads hx).mp hy

/-- **DP-hardness.** -/
theorem dp_hard : DP.Hard (wellFormed ⊓ problem) :=
  DP.hard_of_orderedReduction reduction satUnsat_DP_hard

end EDHard
