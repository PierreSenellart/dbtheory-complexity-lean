import Spec
import Proof.Reduction

/-!
# Proposition 11: 2-Orientability is NP-hard

Following the paper, hardness comes from the Gallai–Roy–Vitaver theorem: a graph
is 3-colorable iff it has an orientation (by a total order of its nodes) whose
longest path has at most 2 edges. So 3-colorability, NP-hard in the library
(`DescriptiveComplexity.threeCol_NP_hard`), FO-reduces to 2-Orientability
(`Proof.threeCol_fo_reduction_twoOrientability`).
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  NP.hard_of_foReduction Proof.threeCol_fo_reduction_twoOrientability threeCol_NP_hard
