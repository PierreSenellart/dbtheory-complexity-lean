import Spec
import Proof.Member
import Proof.Correct

/-!
# Proof of Lemma 6.1 (first sentence)

* Membership in `NP` (`Proof.mem_NP`, in `Proof/Member.lean`): the certificate is a set `V` of
  variables whose constraint of `Δ(DC)` is violated by `δ̂`.
* `NP`-hardness (`Proof.npHard`, in `Proof/Reduce.lean` and `Proof/Correct.lean`): the paper's
  reduction from Hitting Set, instantiated with Vertex Cover (Hitting Set with sets of size
  two), whose `NP`-hardness the library provides.
-/

theorem main : MainStatement := ⟨Proof.mem_NP, Proof.npHard⟩
