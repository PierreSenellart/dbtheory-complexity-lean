import Spec
import Proof.Reduction
import Proof.Weitzman
import Proof.Correct

/-!
Theorem 3.1: reduction from Independent Set (paper, Appendix A.1). A graph with `n ≥ 1`
distinct vertices and target `k` is mapped to the set of its vertices with
`d(u, v) = 1` for adjacent vertices and `2` for other distinct vertices, and threshold
`n + k - 2` (truncated at `0`, which only matters for `n = 1, k = 0`, a yes-instance either
way). The graph without vertices is mapped to a one-point set with threshold `k`.
-/

open Cslib.Complexity

theorem main : MainStatement :=
  IndependentSet_npHard.trans
    ⟨ProofW.toInst, ProofW.computableInPolyTime_toInst, fun x => ProofW.toInst_mem_iff x⟩
