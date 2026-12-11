import Spec
import Proof.Membership
import Proof.Hard
import Proof.R1

/-!
# ⪯^edit-dist-generalization-existence is coNEXPTIME-complete

* Membership (`Gen.mem_coNEXPTIME`): the complement is decided by an `∃SO`
  sentence with exponentially many invented values, which guesses a
  homomorphism from the direct product of `e_q` and the positive examples to a
  negative example (`Proof/Membership.lean`).
* Hardness (`Gen.hard_of`): the wide tiling (NEXPTIME-complete in the library)
  reduces to a product-homomorphism problem (`Proof/R1.lean`), which reduces to
  the complement of the problem (`Proof/R2.lean`).

The semantic core is `Gen.exists_fit_iff` (`Proof/Semantics.lean`): a
generalization exists iff the product of `e_q` and the positive examples has
its distinguished elements in facts and maps to no negative example; on
structures it is restated by `Gen.holds_iff` (`Proof/Bridge.lean`).
-/

theorem main : MainStatement :=
  ⟨Gen.mem_coNEXPTIME, Gen.hard_of Gen.tiling_reduction⟩
