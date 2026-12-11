import Spec
import Proof.Reduction

/-!
# Theorem 6.3 (first sentence): `eval-#ms_ACQ` is `#P`-hard under one-call reductions

The proof follows the reduction of the paper from #PerfMatch, in its incarnation as
#Cycle Cover (the permanent of a 0-1 matrix: the perfect matchings of the bipartite graph
with two copies of the vertices, joined along the arcs), whose one-call `#P`-hardness is
Valiant's theorem in the library (`sharpCycleCover_sharpP_oneCallHard`). The construction
(`Proof.Model`) keeps the key gadget of the paper — the loops `R_{I∖{i}}(yᵢ, yᵢ)` of the
query against the loops `R_I(bⱼ, bⱼ)` of the database, which make every non-injective image
contain a whole `R_I(bⱼ, bⱼ)` — so that the minimal supports are the `n` sets
`R_I(bⱼ, bⱼ)` and one per cycle cover: `#CC = #ms − n` (`Proof.reduction`). The spine of
the paper, which pins `xᵢ` to `aᵢ`, is replaced by the relation name `Rᵢ` of the branch
atom `Rᵢ(xᵢ, yᵢ)` (only `aᵢ` has `Rᵢ`-facts leaving it among the `a`'s); the paths
`R₁ ⋯ Rₙ` become single atoms.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  CountingClass.OneCallHard.of_oneCall Proof.reduction sharpCycleCover_sharpP_oneCallHard
