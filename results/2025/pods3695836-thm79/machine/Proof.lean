import Spec
import Proof.Sort
import Proof.Repair
import Proof.Reduction
import Proof.Correct

/-!
# Proof of Theorem 7.9

Following the paper (proof of Theorem 7.9 via Lemma 7.3, Appendix K): a polynomial-time
reduction from SIMPLE MAX CUT. With `s = 0`, `t = -1` and `m = (number of edge facts) + 1`, the
bound `F_SUM({{s, K#t}}) = -K`, and GLB-CQA on the constructed database is at most `-K` iff the
graph has a cut with at least `K` edges.

* `Proof/Reduction.lean`: the database `db_G` and the certificate that the map is polynomial-time
  for `Spec.enc` (the sorted finite-set encoding is produced by a certified selection sort,
  `Proof/Sort.lean`).
* `Proof/Repair.lean`: generic facts about repairs.
* `Proof/Correct.lean`: correctness of the reduction.
-/

open Cslib.Complexity

theorem main : MainStatement := fun q =>
  SimpleMaxCut_npHard.trans ⟨ProofRed.red q, ProofRed.red_poly q, fun x => ProofCorrect.correct q x⟩
