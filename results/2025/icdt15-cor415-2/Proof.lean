import Spec
import Proof.Main

open DescriptiveComplexity

/-- Corollary 4.15, item 2 (DP-hardness): with at most two input examples,
⪯^cod-specialization-verification is DP-hard on well-formed structures. The proof is a
relativized ordered first-order reduction from SAT-UNSAT (`Red.reduction`), following the
paper: `q` is a ⪯^cod-specialization for `(q, E)` iff `q` fits `E`, and fitting is DP-hard
with one positive and one negative example. -/
theorem main : MainStatement :=
  ⟨Red.N2, DP.hard_of_relOrderedReduction Red.reduction satUnsat_DP_hard⟩
