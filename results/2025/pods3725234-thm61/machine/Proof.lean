import Spec
import Proof.Final

/-!
# Proof of Theorem 6.1

For every odd `k`, `k`-Counterfactual Explanation(ℝ, D₁) restricted to `|S⁺| = |S⁻| = (k + 1)/2`
is NP-complete:

* membership in NP (`Proof.mem_NP`): a counterfactual explanation can be taken rational and of
  polynomial size, by the linear program of its cell (`Proof.LP.round`), and the verifier checks it
  with integer arithmetic (`Proof.checkI`);
* NP-hardness (`Proof.npHard`): the paper's reduction from the half-value knapsack problem, here
  from Partition (weights `2aᵢ`, values `aᵢ`), combined with the paper's extra coordinate and filler
  points for general `k` (`Proof.red`, `Proof.red_isYes_iff`).
-/

theorem main : MainStatement := by
  rintro ⟨k, hk⟩
  exact ⟨Proof.mem_NP hk, Proof.npHard hk⟩
