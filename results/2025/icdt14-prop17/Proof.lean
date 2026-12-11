import Spec
import Proof.Membership
import Proof.HardnessCorrect

/-!
# Proposition 17 (first sentence): existence of a (δ ≤ τ)-repair is NP-complete

* Membership (`RepairProof.mem_sigma`): a `Σ₁` definition guessing the repair,
  bijections certifying the counts of the repaired database, injections
  certifying the inconsistency of the original one, and multiplication
  certificates comparing the rationals (metric axioms and threshold).
* Hardness (`RepairProof.Hard.hard`): an ordered first-order reduction from
  Exact Cover, the reduction of the paper (case 1, from exact cover by 3-sets)
  generalized to sets of arbitrary size.
-/

open DescriptiveComplexity

theorem main : MainStatement := ⟨RepairProof.mem_sigma, RepairProof.Hard.hard⟩
