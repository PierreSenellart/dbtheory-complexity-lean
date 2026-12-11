import Spec
import Proof.Struct
import Proof.Hard

/-!
# Corollary 4.7(1), second sentence: proof

* Membership (`Proof.mem_coNP`): the complement of `wellFormed b ⊓ problem b` is defined by
  a `Σ₁` sentence. It guesses the alignment relations used to compare binary numbers and
  tuples, and a homomorphism from the product of `e_q` with the positive examples into a
  negative example. The paper's argument is Theorem 4.4 with Corollary 4.5: a
  ⪯^cod-generalization exists iff the most-specific fitting CQ of
  `(E⁺ ∪ {e_q}, E⁻)` exists (`Proof.isYes_iff`).
* Hardness (`Proof.hard_coNP`): non-3-colorability reduces to the problem with a single
  negative example (bound `1`).
-/

theorem main : MainStatement :=
  ⟨fun q => Proof.mem_coNP q, ⟨1, Proof.hard_coNP⟩⟩
