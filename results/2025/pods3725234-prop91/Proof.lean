import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Proposition 9.1: `p`-BMCF is NP-complete, for every `p ≥ 0`

* Membership (`Spec.mem_NP`, in `Proof.Membership`): an existential second-order definition
  guessing the set `T` of flipped columns, the light rows, and the injections witnessing the
  cardinality comparisons; that at most `p` rows are not light is first order.
* Hardness (`BMCFRed.reduction`, in `Proof.Interp` and `Proof.Hardness`): the reduction of the
  paper from Vertex Cover (incidence matrix of the edges, an extra all-ones column, budget
  `k + 1`), with `p` extra rows of zeros, which are never light, so that plain Vertex Cover
  (NP-hard by `DescriptiveComplexity.vertexCover_NP_hard`) reduces directly.
-/

open DescriptiveComplexity

theorem main : MainStatement := fun q =>
  ⟨Spec.mem_NP q, NP.hard_of_orderedReduction (BMCFRed.reduction q) vertexCover_NP_hard⟩
