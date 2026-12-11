import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Lemma 6.1, second sentence

Deciding `δ̂ ∉ Δ(DC)` is NP-complete, even under the promise `λ δ̂ ∈ Δ(DC)` for some
`λ > 1`.

* Membership (`DCProof.membership`): a `Σ₁` sentence guesses the set `V` violating the
  constraint of `Δ(DC)` and certifies, by long divisions written in binary along
  `|A|²` steps and a running sum, that the coordinates of the entries `V` cuts add up
  to less than `1` (`Proof/Kernel.lean`, `Proof/Arith.lean`).
* Hardness (`DCProof.hardness`): an ordered first-order reduction from SAT whose images
  are well-formed and satisfy the promise (`Proof/Hardness.lean`).
-/

theorem main : MainStatement :=
  ⟨DCProof.membership, DCProof.hardness⟩
