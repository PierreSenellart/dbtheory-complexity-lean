import Spec
import Proof.Red
import DescriptiveComplexity.Problems.MaxCut

/-!
# Theorem 7.9

Proof of `MainStatement`, following the proof of Lemma 7.3 (Appendix K of the full version),
specialized to `SUM` with the bounded descending chain given by `t = -1` (Theorem 7.9): an ordered
first-order reduction from Max Cut (`Proof79.red`), whose NP-hardness is in the library
(`DescriptiveComplexity.maxCut_NP_hard`).
-/

open DescriptiveComplexity

theorem main : MainStatement := fun q =>
  NP.hard_of_orderedReduction (Proof79.red q) maxCut_NP_hard
