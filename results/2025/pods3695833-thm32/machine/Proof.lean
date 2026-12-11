import Spec
import Proof.Weitzman
import Proof.Construction
import Proof.Correct

/-!
# Theorem 3.2: DiversityComputation[δ_W] on 5-tuples with the Hamming distance is NP-hard

The paper reduces Independent Set on graphs of maximum degree `3`, realising the graph by 5-tuples
at Hamming distance `4` on edges and `5` otherwise, and then argues that `G` has an independent set
of size `k` iff `δ_W(S) ≥ 4 (n - k) + 5 (k - 1)`. The library has no degree-bounded Independent
Set, so we reduce from 3SAT-3 (`Cslib.Complexity.ThreeSATThree_npHard`) through Karp's occurrence
graph, which (after removing tautological clauses) is realised by 5-tuples in the same way
(`Proof.Construction`). The counting argument of the paper is `Proof.exists_far_iff`.
-/

open Cslib.Complexity

theorem main : MainStatement :=
  ThreeSATThree_npHard.trans
    ⟨Proof.reduce,
      Proof.ComputableInPolyTime.of_enc_eq Proof.reduceRaw_polyTime Proof.enc_reduce,
      Proof.mem_iff_reduce⟩
