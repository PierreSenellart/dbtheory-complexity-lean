import Spec
import Proof.Member
import Proof.Hard

/-!
# Proof of Theorem 7.1

`k-Counterfactual Explanation({0,1}, D_H)` is NP-complete for every fixed odd `k = 2p + 1`.

* Membership (`Proof.mem_NP`): the certificate is the counterfactual explanation `ȳ`; the
  verifier decides the optimistic `k`-NN classifier through the counting criterion
  `Proof.classifiesPositive_iff`.
* Hardness (`Proof.npHard`): a reduction from the library's `VertexCover`, composing the two
  reductions of the paper's proof (partial vertex cover → `p`-BMCF → counterfactual explanation)
  into one (`Proof.red`).
-/

theorem main : MainStatement := by
  rintro ⟨k, p, rfl⟩
  exact ⟨Proof.mem_NP _, Proof.npHard p⟩
