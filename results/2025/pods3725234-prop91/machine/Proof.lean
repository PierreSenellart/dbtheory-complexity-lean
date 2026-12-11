import Spec
import Proof.Verifier
import Proof.Reduction

/-!
# Proof of Proposition 9.1: `p`-BMCF is NP-complete, for every `p ≥ 0`

* Membership in NP (`BMCF.mem_NP`): the certificate is the mask of the flipped columns, checked
  in polynomial time (`BMCF.check`).
* NP-hardness (`BMCF.npHard`): the paper's reduction from Vertex Cover (transposed incidence
  matrix extended with a column of `1`s, bound `k + 1`), with `p` all-zero rows added to absorb
  the `p` rows that may fail (`BMCF.red`, `BMCF.red_mem_iff`).
-/

theorem main : MainStatement := fun q => ⟨BMCF.mem_NP q, BMCF.npHard q⟩
