import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Proof of Proposition 17 (first sentence)

* Membership in NP (`Proof.Ver.mem_NP`): the certificate is the repair, checked in polynomial
  time ("membership in NP is straightforward").
* NP-hardness (`Proof.Red.npHard`): the reduction from exact cover by 3-sets of Case 1 of the
  paper's proof (Proposition 16 of the full version), with a single attribute, `Γ = {(0), (3)}`
  at every point, one cell per element and `τ = 1`; the source problem is NP-hard by
  `Cslib.Complexity.ThreeExactCover_npHard`.
-/

theorem main : MainStatement := ⟨Proof.Ver.mem_NP, Proof.Red.npHard⟩
