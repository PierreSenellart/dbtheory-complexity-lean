import Spec
import Proof.PolyTime

/-!
# Proof of Theorem 7.4 (coNP-hardness of `k`-Check Sufficient Reason({0,1}, D_H))

We reduce Vertex Cover (NP-hard, from the library) to the complement of the problem, following
the proof of Theorem 7 in the full version of the paper:

* `ProofCore.reduce` builds, from a graph and a target `K`, the instance `(S⁺, S⁻, 0̄, ∅)` of the
  paper (after padding the graph with `n - 2K` fresh vertices adjacent to every vertex when
  `2K < n`; the trivial cases `K > n`, `K ≥ n - 1` and `K = 0` are sent to fixed instances);
* `ProofCore.reduce_correct`: the graph has a vertex cover of size `K` iff the empty set is not a
  sufficient reason (properties (1) and (2) of the paper are `ProofCore.prop1`, `ProofCore.prop2`);
* `ProofCore.pt_reduce`: the reduction is polynomial-time with respect to `Spec.enc` (the sets
  are output sorted, by an insertion sort, `ProofSort.sortDedup`).
-/

open Cslib.Complexity

theorem main : MainStatement := by
  intro q
  have h : PolyTimeReducible encVertexCoverInstance Spec.enc VertexCoverᶜ
      {i | Problem.IsYes q i} :=
    ⟨ProofCore.reduce q, ProofCore.pt_reduce q, fun x => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      rw [ProofCore.reduce_correct q x, not_not]⟩
  exact VertexCover_npHard.compl.trans h
