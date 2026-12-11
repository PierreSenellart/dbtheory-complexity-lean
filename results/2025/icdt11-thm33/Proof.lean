import Spec
import Proof.Final

/-!
# Theorem 33: all-E-graph-instance termination of EqSat is undecidable (RE-hard)

Following Appendix D.2 of the paper, Post's correspondence problem reduces to the problem:
`Red.reduction` is a (relativized, ordered) first-order reduction from the library's `PCP`, which
is RE-hard (`DescriptiveComplexity.pcp_RE_hard`), to `Spec.wellFormed ⊓ Spec.problem`.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  RE.hard_of_relOrderedReduction Red.reduction pcp_RE_hard
