import Spec
import Proof.Kernel
import Proof.Hard

/-!
# Theorem 4, item 1: LearningTreeTransformations with `s = 1` is NP-complete

* Membership (`LTT.mem_NP`): a `Σ₁` definition guessing, per mark, a transformation stored in
  a representative pair, together with its matches (`Proof/Cert.lean`, `Proof/Complete.lean`,
  `Proof/Kernel.lean`).
* Hardness (`LTTHard.hard`): an ordered first-order reduction from Vertex Cover, following the
  proof of Proposition 5 of the paper (`Proof/Hard.lean`).
-/

theorem main : MainStatement := ⟨LTT.mem_NP, LTTHard.hard⟩
