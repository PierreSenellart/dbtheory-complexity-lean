import Spec
import Proof.Main

/-!
# Proposition 3.10: testing strong minimality of (U)CRPQs is EXPSPACE-hard

The proof follows the paper (Figueira, Morvan, Romero, *Minimizing Conjunctive
Regular Path Queries*): the hard query is the one of Proposition 3.3,
`x' —#K₀#→ y' ∧ ⋀_j x —L_j ∪ {@_j}→ y`, built from Figueira's reduction of the
tiling of a corridor of width `2ⁿ` to the containment of CRPQs (Proposition 6.1).

* `Proof.HardQuery.stronglyMinimal_iff` (Part A, `Proof/StrongMin.lean`): the query
  is strongly minimal iff some word of `K₀` has no infix in every `L_j`
  (the argument of the proof of Proposition 3.10 in the paper, the converse direction
  being proved directly rather than through Theorem 3.7).
* `Proof.wideCorridor_iff` (Part B, `Proof/PartB.lean`): that condition holds iff the
  corridor can be tiled.
* `theReduction` (Part C, `Proof/Main.lean`): the query is written by a relativized
  first-order interpretation as a token string with binary numbers, read back by
  `Spec.problem`; with the library's EXPSPACE-hardness of the wide corridor
  (`DescriptiveComplexity.wideCorridor_EXPSPACE_hard`), this gives the hardness.
-/

theorem main : MainStatement := fun q =>
  DescriptiveComplexity.EXPSPACE.hard_of_relOrderedReduction (theReduction q)
    DescriptiveComplexity.wideCorridor_EXPSPACE_hard
