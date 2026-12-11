import Proof.HardMain
import DescriptiveComplexity.Problems.SatUnsat.Hardness

/-!
# DP-hardness, for the bound `1`

SAT-UNSAT reduces to `wellFormed 1 ⊓ problem 1` by a relativized ordered first-order
reduction (`Hard.red`), so the latter is DP-hard.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Hard

/-- The reduction from SAT-UNSAT. -/
noncomputable def red : SATUNSAT ≤ʳᶠᵒ[≤] (Spec.wellFormed 1 ⊓ Spec.problem 1) where
  Tag := HT
  dim := 3
  toRelInterpretation := interp
  dom_nonempty A _ _ _ _ := ⟨.vt, fun _ => Classical.arbitrary A, by
    rw [show interp.domFormula HT.vt = domF HT.vt id from rfl, realize_domF]
    trivial⟩
  correct A _ _ _ _ := by
    rw [DecisionProblem.min_holds]
    change SatWith A (clSym true) (litSym true true) (litSym true false) ∧
        ¬ SatWith A (clSym false) (litSym false true) (litSym false false) ↔
      Spec.wellFormed 1 (Out A) ∧ (Finite (Out A) ∧ Problem.IsYes 1 (Spec.readInst 1 (Out A)))
    rw [Spec.readInst_eq linLt, isYes_iff, satWith_iff, satWith_iff]
    exact ⟨fun h => ⟨wf_out, inferInstance, h⟩, fun h => h.2.2⟩

/-- **DP-hardness** for the bound `1`. -/
theorem hard : DP.Hard (Spec.wellFormed 1 ⊓ Spec.problem 1) :=
  DP.hard_of_relOrderedReduction red satUnsat_DP_hard

end Hard
