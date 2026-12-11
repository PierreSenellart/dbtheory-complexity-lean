import Spec
import Proof.HardInterp
import Proof.Mem

/-!
# Theorem 3.6, item 4: `WhyMultiplicity_UN[C]` is NP-complete in data complexity

* Membership, for every Datalog query: `ProofDC.Mem.mem_NP`. The certificate is the compact
  representation of an unambiguous proof tree as an acyclic graph over its labels, with the
  leaf counts written in binary (Section 5.4 of the paper).
* Hardness, for a fixed linear query (hence for both classes): `ProofDC.Hard.hard`, by an
  ordered first-order reduction from Exact Cover.
-/

open DescriptiveComplexity

theorem main : MainStatement :=
  ⟨fun q => ProofDC.Mem.mem_NP q, fun c => ⟨ProofDC.Hard.param c, rfl, ProofDC.Hard.hard c⟩⟩
