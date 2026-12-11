import Spec
import Proof.Hard.Reduction
import Proof.Mem.Member

/-!
# Theorem 5.15(3): `⪯^edit-dist`-generalization-verification is in `Σᵖ₃` and `Πᵖ₂`-hard

* Membership (`Mem.membership`): the second-order sentence `∃ B1 ∀ B2 ∃ B3. kerF`, whose
  blocks guess the certificates of the candidate (cores, renaming, homomorphisms), a potential
  better generalization, and its refutation (a homomorphism to a negative example, a
  non-surjective endomorphism, or an injection between the symmetric differences).
* Hardness (`Hard.hard`): an ordered first-order reduction from `∀∃`-QBF.
-/

theorem main : MainStatement := ⟨Mem.membership, Hard.hard⟩
