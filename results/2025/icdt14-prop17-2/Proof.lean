import Spec
import Proof.Correct

/-!
# Proposition 17, case 2: NP-hardness of the existence of a `(δ ≤ τ)`-repair

The paper's reduction from CNF satisfiability (`Proof.satReduction`, built in
`Proof.Interp` and proved correct in `Proof.Correct`) is an ordered first-order
reduction from SAT, which the library proves NP-hard (`sat_NP_hard`).
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  NP.hard_of_orderedReduction Proof.satReduction sat_NP_hard
