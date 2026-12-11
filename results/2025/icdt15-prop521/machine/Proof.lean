import Spec
import Proof.Hard
import Proof.Pi2

/-!
# Proposition 5.21: testing `sdi-dist(q, q') ≤ 1/k` is in `Π₂ᵖ` and NP-hard

* `Proof.mem_PiP2` (in `Proof/Pi2.lean`): membership in `Π₂ᵖ`, by co-guessing an assignment `h`
  such that the image instance `h(q)` (or `h(q')`) has fewer than `k` facts, and guessing a
  homomorphism witnessing that the other query has the same answer on it.
* `Proof.npHard` (in `Proof/Hard.lean`): NP-hardness, by reduction from 3-colorability; for
  `k` above the size of a distinguishing instance the test is query equivalence.
-/

theorem main : MainStatement := ⟨Proof.mem_PiP2, Proof.npHard⟩
