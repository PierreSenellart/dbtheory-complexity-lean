import Spec
import Proof.HardRed
import Proof.CFMem

/-- **Theorem 6.1.** For every odd `k`, `k`-Counterfactual Explanation over `ℝ` under the ℓ₁
distance is NP-complete, even with `|S⁺| = |S⁻| = (k+1)/2`: membership by an ordered
first-order reduction to 0-1 INTEGER PROGRAMMING (`CF.Mem.mem`), hardness by a reduction from
KNAPSACK (`CF.Hard.np_hard`). -/
theorem main : MainStatement := fun q => ⟨CF.Mem.mem q, CF.Hard.np_hard q⟩
