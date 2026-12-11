import Proof.Acyclic
import Proof.PolyTime

/-!
# Proof of Theorem 6.3 (second sentence): `eval-#^fms_ACQ` is #P-hard

We reduce from counting the perfect matchings of a bipartite graph given by its biadjacency
table, which the library proves #P-hard under metric reductions
(`Cslib.Complexity.bipartitePerfectMatchingCount_sharpPMetricComplete`, Valiant's theorem). The
paper reduces from the same problem (#PerfMatch).

## Relation to the paper's proof

The paper proves the first sentence of Theorem 6.3 (counting all minimal supports, `eval-#^ms`)
with the gadget of its Figure 6, and derives the second sentence by summing
`#^fms_q(k, D)` over all `k`, which uses several oracle calls. `MainStatement` asks for a
*metric* reduction, with a single oracle call, so we reduce directly to `eval-#^fms_ACQ`.
The paper's gadget uses self-joins and supports `S_j` to rule out non-injective matchings by
minimality. The size parameter `k` lets us do this more simply. The query
`q_n = ⋀ᵢ R(2i, yᵢ) ∧ ⋀ⱼ R(zⱼ, 2j+1)` (self-joins on a single binary relation `R`, with
constants, which the class ACQ of the second sentence allows) has the edge covers of the graph
as its supports. With `k = n`, its minimal supports of size `k` are exactly the perfect
matchings (`Reduction.countFixedSizeMS_eq`). Distinct atoms of `q_n` share no variable, so
`q_n` is acyclic (`Reduction.isAcyclic_query`).

The empty table (`n = 0`) has one perfect matching. Its query is empty, and so not acyclic,
which gives count `0`. The recovery map `Reduction.post` handles this case.
-/

open Turing.MultiTapeTM Problem Reduction Cslib.Complexity

theorem main : MainStatement := by
  refine bipartitePerfectMatchingCount_sharpPMetricComplete.2.trans
    ⟨inst, post, inst_polyTime, post_polyTime, fun A => ?_⟩
  rw [bipartitePerfectMatchingCount_eq_zeroOnePermanent, zeroOnePermanent_eq_card]
  rcases A with _ | ⟨row, A'⟩
  · simp [post]
  · have hn : 0 < (row :: A').length := by simp
    have hc : count (inst (row :: A')) =
        countFixedSizeMS (query (row :: A').length) (row :: A').length (db (row :: A')) := by
      unfold count
      exact ite_eq_left_of_eq_true _ _ (eq_true ⟨isAcyclic_query hn, overCommonSchema (row :: A')⟩)
    simp only [post, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    rw [hc, countFixedSizeMS_eq]
    rfl
