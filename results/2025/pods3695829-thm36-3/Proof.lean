import Spec
import Proof.Chain
import Proof.Cert
import Proof.Formula
import Proof.Kernel
import Proof.Member
import Proof.Hard

/-!
# Theorem 3.6, item 3: `WhyMultiplicity_NR[LDat]` is NP-complete in data complexity

* Membership (`WM.mem_NP`): for every linear query `q`, an existential second-order sentence
  guesses the spine of a non-recursive proof tree (its rule applications, their order) and a
  matching between leaves and counters (`Proof/Cert.lean`, `Proof/Kernel.lean`).  For linear
  programs non-recursive proof trees are chains of rule applications (`Proof/Chain.lean`), which
  is the observation the paper's upper bound rests on.
* Hardness (`WM.hard_q0`): a first-order reduction from Directed Hamilton Circuit to a fixed
  linear query (`Proof/Hard.lean`), in the spirit of the paper's Lemma 5.4.
-/

theorem main : MainStatement :=
  ⟨fun q => WM.mem_NP q, ⟨WM.q0, WM.hard_q0⟩⟩
