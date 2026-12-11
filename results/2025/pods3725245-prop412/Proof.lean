import Spec
import Proof.Reduction

/-!
# Proposition 4.12: `Res_set(axb|cxd)` is NP-hard

Following the paper, we reduce from Vertex Cover using the gadget of the
full version (Figure 4a): every vertex `v` becomes a fact `a(s_v, t_v)`, and
every (directed, loop-free) edge `(u, v)` a copy of the gadget glued to `t_u`
and `t_v`. The threshold becomes `k + 4·|E|`. See `Proof/Reduction.lean` for
the first-order interpretation and `Proof/Forward.lean`, `Proof/Backward.lean`
for its correctness.
-/

open DescriptiveComplexity in
theorem main : MainStatement :=
  NP.hard_of_foReduction PropProof.vertexCover_fo_reduction_res vertexCover_NP_hard
