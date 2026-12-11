import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Theorem 4.6, item 1: `MA^PJ_bound` is NP-complete

* Membership in NP, for every schema `Σ`: `Proof.mem_NP` (an existential
  second-order definition, `Proof/Membership.lean`, resting on the certificate
  form of the repair semantics, `Proof/Cert.lean`).
* NP-hardness, for the schema `{P/1, F/2}`: `Proof.hard_NP` (the paper's
  reduction from set cover, `Proof/Hardness.lean`).
-/

theorem main : MainStatement :=
  ⟨fun q => Proof.mem_NP q, ⟨Proof.q0, Proof.hard_NP⟩⟩
