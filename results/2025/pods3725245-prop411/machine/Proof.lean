import Spec
import Proof.Final

/-!
# Proposition 4.11: gadgets imply NP-hardness of `RES_set(L)`

Following the paper, we reduce from vertex cover (`Cslib.Complexity.VertexCover_npHard`): a graph
is encoded by gluing copies of the gadget along the vertex facts `s_u -a-> t_u`
(`Proof.factList`, Definition 4.5), and the target becomes `k + |E| (m - 1)`, where the gadget
condenses to an odd path with `2m` nodes.

* `Proof.walk_cases`, `Proof.match_eq_comp`: Claim 4.6, the hypergraph of matches of the encoding
  is the composite of copies of the hypergraph of matches of the completion.
* `Proof.comp_condensation`: Claims 4.8 and 4.12, condensing every copy preserves the existence of
  hitting sets of a given size.
* `Proof.path_cover`: Proposition 4.2, hitting sets of the odd subdivision versus vertex covers.
* `Proof.redInst_polyTime`: the reduction is polynomial-time for `Spec.enc` (with the facts
  sorted by an insertion sort, `Proof.sortWords`).
-/

theorem main : MainStatement := fun q =>
  Cslib.Complexity.VertexCover_npHard.trans (Proof.main_reduction q)
