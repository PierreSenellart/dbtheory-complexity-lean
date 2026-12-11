import Spec
import Proof.Main

/-!
# Theorem 3.2 (decision variant)

The DiversityComputation[δ_W] problem for sets of 5-tuples under the Hamming distance is
NP-hard: 3-dimensional matching (NP-hard in the library) reduces to it by an ordered
first-order reduction (`Proof.reduction`). See `Proof/Interp.lean` for the construction
and how it relates to the paper's proof.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  NP.hard_of_orderedReduction Proof.reduction threeDimMatching_NP_hard
