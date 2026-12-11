import Spec
import Proof.Correct

/-!
# Theorem 3.1: the decision variant of `DiversityComputation[δ_W]` is NP-hard

By the ordered first-order reduction `indSet_ordered_fo_reduction_weitzman`
from Independent Set (NP-hard in the library, `indSet_NP_hard`). See
`Proof/Interp.lean` for the construction and `Proof/Correct.lean` for its
correctness.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  NP.hard_of_orderedReduction indSet_ordered_fo_reduction_weitzman indSet_NP_hard
