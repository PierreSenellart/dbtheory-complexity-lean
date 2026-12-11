import Spec
import Proof.MemMain
import Proof.HardBwd

/-!
# Theorem 3.6, item 3: `WhyMultiplicity_NR[LDat]` is NP-complete in data complexity

* Membership (`ProofAux.member`): for a linear program, a proof tree is a spine of rule
  applications with extensional side leaves, and a non-recursive one has pairwise distinct spine
  labels, hence polynomially many of them. The certificate is the spine (for each step, the values
  of the variables, the head fact and the body facts); the verifier rebuilds the tree and checks
  it, including the bag of leaves with multiplicities.
* Hardness (`ProofAux.hard`): the reduction of Lemma 5.4 of the paper, from directed
  Hamiltonian cycle, with the linear query `σ1, …, σ5` (`ProofAux.hamQ`).
-/

theorem main : MainStatement :=
  ⟨ProofAux.member, ⟨ProofAux.hamQ, ProofAux.hard⟩⟩
