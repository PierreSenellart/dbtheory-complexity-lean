import Spec
import Proof.Reduction

/-!
# Proposition 5: LearningTreeTransformations (`s = 1`, binary trees, binary alphabet) is NP-hard

By a first-order reduction (relativized, over ordered inputs) from VERTEX COVER, following the
binary-alphabet version of the paper's proof (Appendix A.1): see `Proof/Core.lean` for the
trees and the combinatorial core, and `Proof/Reduction.lean` for the correctness of the
reduction.
-/

theorem main : MainStatement :=
  DescriptiveComplexity.NP.hard_of_relOrderedReduction Prop5.vertexCover_reduction
    DescriptiveComplexity.vertexCover_NP_hard
