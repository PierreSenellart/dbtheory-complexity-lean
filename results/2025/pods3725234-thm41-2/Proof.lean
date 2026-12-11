import Spec
import Proof.Main

/-!
# Theorem 4.1 (2): `k`-Minimum Sufficient Reason({0,1}, D_H) is NP-hard for every odd `k`

By an ordered first-order reduction from Vertex Cover (`DescriptiveComplexity.vertexCover_NP_hard`),
`vertexCover_ordered_fo_reduction_msr`. It follows the paper's reduction for `k = 1` (each edge is
a negative example, guarded by the two positive examples obtained by flipping one endpoint), with
two changes:

* for general odd `k = 2r + 1`, every edge gets `r + 1` copies, each with its own extra
  component, shared by the negative copy and its two guards. This keeps the guards injective,
  and an uncovered edge gives `r + 1` nearest negative examples;
* a disjoint dummy edge is added and the bound is `ℓ = |K| + 1`, so that the input requirements
  `n > 0`, `|S⁺ ∪ S⁻| ≥ k` and `ℓ > 0` always hold (the paper's argument for `k ≥ 3` uses
  `ℓ = 0`, which the formalized problem rules out).
-/

theorem main : MainStatement := fun q =>
  DescriptiveComplexity.NP.hard_of_orderedReduction (vertexCover_ordered_fo_reduction_msr q)
    DescriptiveComplexity.vertexCover_NP_hard
