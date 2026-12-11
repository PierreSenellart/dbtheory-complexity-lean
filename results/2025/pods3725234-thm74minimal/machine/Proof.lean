import Spec
import Proof.Main

/-!
# Theorem 7.4 (k-Minimal Sufficient Reason part)

For every odd `k = 2c + 1 ≥ 3`, `k`-Minimal Sufficient Reason({0,1}, D_H) is NP-hard: Vertex Cover
reduces to it in polynomial time (`Proof.reduction`).

The reduction follows the idea of the paper's proof of Theorem 7.4 (edge vectors against the
all-zeros and all-ones vectors), but the paper's reduction (with `X = ∅`) maps Vertex Cover to the
*complement* of the problem, which gives coNP-hardness. To obtain NP-hardness as stated, the
construction here swaps the roles of `S⁺` and `S⁻`, adds one gate coordinate and takes `X = {gate}`:
`{gate}` is always a sufficient reason, and it is minimal exactly when `∅` is not, which happens
exactly when the graph has a vertex cover of the required size. See `Proof/Correct.lean`.
-/

theorem main : MainStatement := fun q =>
  Cslib.Complexity.VertexCover_npHard.trans (Proof.reduction q)
