import Spec
import Proof.Red

/-!
# Proof of Theorem 14

`MainStatement`: testing whether a tree pattern transformation with interval
variables, each occurring at most once in the body and at most once in the head,
transforms a tree into a tree is NP-hard.

The proof is a relativized ordered first-order reduction from 3-colourability
(`Thm14.reduction`), whose NP-hardness is in the library
(`DescriptiveComplexity.threeCol_NP_hard`). The reduction differs from the one of
the paper (which goes through PartitionedRewriting and perfect codes in 3-regular
graphs), but uses the same source of hardness: the choice of the intervals
captured by interval variables, each used once; see `Proof/Inst.lean`.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  NP.hard_of_relOrderedReduction Thm14.reduction threeCol_NP_hard
