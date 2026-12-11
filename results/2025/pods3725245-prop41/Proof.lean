import Spec
import Proof.Reduction

/-!
# Proof of Proposition 4.1: `RES_set(aa)` is NP-hard

Following the paper, we reduce from Vertex Cover (NP-hard in the library,
`DescriptiveComplexity.vertexCover_NP_hard`): each edge of the input graph is
replaced by the gadget of Figure 3b, endpoint facts `s_u → t_u` being shared
between the gadgets of the edges incident to `u`. The graph of `aa`-matches of
the resulting database is the 5-subdivision of the graph, so its resilience is
`k + 2m` exactly when the graph has a vertex cover of size `k`
(Proposition 4.2); see `Proof.Core` for this combinatorial heart, and
`Proof.Interp`/`Proof.Reduction` for the reduction as a relativized ordered
first-order interpretation landing in well-formed structures.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  NP.hard_of_relOrderedReduction Proof.vertexCover_reduction vertexCover_NP_hard
