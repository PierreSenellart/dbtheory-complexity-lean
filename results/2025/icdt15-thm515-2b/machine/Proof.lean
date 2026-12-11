import Spec
import Proof.Member
import Proof.Hard

/-!
# Proof of Theorem 5.15(2), second sentence

* Membership (`Proof.mem_coNP`): by Theorem 5.9 a repair exists iff a candidate CQ fits `E`
  (`Proof.isYes_iff`). A fitting candidate exists iff the distinguished tuple of the product of the
  (at most `b`) positive examples is safe and no negative example admits a homomorphism from the
  expansion of the product (`Proof.key`); a homomorphism is a polynomial certificate, checked in
  polynomial time (`Proof.check_pt`).
* Hardness (`Proof.hard`): for two examples, non-3-colorability reduces to the problem
  (`Proof.red`), as in the fitting-existence lower bound of [CD15] cited by the paper.
-/

theorem main : MainStatement :=
  ⟨fun q => Proof.mem_coNP q, ⟨(show Problem.Param from (2 : ℕ)), Proof.hard⟩⟩
