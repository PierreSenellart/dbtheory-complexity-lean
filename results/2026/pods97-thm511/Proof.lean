import Spec
import Proof.Reduction

/-!
# Theorem 5.11: #ADORNMENTS is #P-hard

Following the paper's proof (Appendix A.2), from the counting of the models of a monotone
2-CNF; see `Proof/Reduction.lean` for the reduction and how it departs from the paper's.
-/

theorem main : MainStatement :=
  DescriptiveComplexity.CountingClass.OneCallHard.of_oneCall
    sharpAllIndependentSets_oneCall_adornments
    DescriptiveComplexity.sharpAllIndependentSets_sharpP_oneCallHard
