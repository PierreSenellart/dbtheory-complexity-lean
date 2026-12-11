import Spec
import Proof.Hard

/-!
# Corollary 4.7(1), second sentence

* Membership (`ProofQR.mem_coNP`): by Theorem 4.4(1) and Corollary 4.5, a ⪯^cod-generalization
  for a well-formed `(q, E)` exists iff the CQ whose canonical example is the direct product
  `e_q × Π E⁺` is safe and fits `E⁻` (`ProofQR.gen_iff`). For a bounded number of examples this
  product has polynomial size, and a homomorphism from it to a negative example is a polynomial
  certificate for the complement.
* Hardness (`ProofQR.hard`): with one negative example `K₃`, no positive examples and a Boolean
  query, the problem is the complement of 3-colorability.
-/

theorem main : MainStatement :=
  ⟨ProofQR.mem_coNP, ⟨1, ProofQR.hard⟩⟩
