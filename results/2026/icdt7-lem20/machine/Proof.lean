import Spec
import Proof.PolyTime
import Proof.Count

/-!
# Proof of Lemma 20

The paper reduces counting knapsack to the Shapley value of the capacity player, through `ℓ + 1`
Shapley values and the inversion of a factorial matrix. We follow its analysis of marginal
contributions (Equation (11)), applied to an item player of weight `1`: that player's marginal
contribution to a coalition is `-1` exactly when the coalition contains the capacity player and its
items weigh exactly `d` (`Proof.scaledShapley_item`). This turns one Shapley value into a weighted
count of exact subset sums. Encoding the bipartite graph of a 0/1 matrix as weights
`2^{B i} + 2^{B (n + j)}`, these subsets are exactly the perfect matchings, which all have `n`
items (`Proof.sols_eq`). So `Problem.count` of the reduced instance is `(n + 1)! (n² - n)!` times
the permanent (`Proof.count_red`), a single-query (metric) reduction from the 0/1 permanent, which
is `#P`-hard by Valiant's theorem (`zeroOnePermanent_sharpPMetricComplete`). A metric reduction
to a function with polynomially many bits is a polynomial-time oracle computation reading those
bits (`MetricReducible.computableInPolyTimeWithOracle`).
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof

theorem mult_pos (n : ℕ) : 0 < mult n := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

/-- The 0/1 permanent reduces to `Problem.count` with one query. -/
theorem metricReducible :
    MetricReducible encBoolTable Spec.enc encNat encNat ZeroOnePermanent Problem.count :=
  ⟨red, post, polyTime_red, polyTime_post, fun A => by
    rw [post, count_red, Nat.mul_div_cancel_left _ (mult_pos _)]⟩

end Proof

theorem main : MainStatement := by
  intro α enc f hf
  exact ((zeroOnePermanent_sharpPMetricComplete.2.trans Proof.metricReducible) enc f hf
    ).computableInPolyTimeWithOracle Proof.count_lt
