import Spec
import Proof.Red.Member
import Proof.Hard.Reduction

/-!
# Theorem 3.6 (1): `WhyMultiplicity_ALL[C]` is NP-complete in data complexity, `C ∈ {Dat, LDat}`

* Membership (`Proof.Red.mem_NP`), for every Datalog query: an ordered first-order reduction
  (`Proof.Red.whyToHF`) maps an instance to its ground hypergraph, and the existence of a proof
  tree with the given bag of leaves is the existence of a *hyperflow* – multiplicities of the
  ground hyperedges satisfying conservation, the bag equations and reachability (Lemma 5.1/5.2
  of the paper) – which is defined by an existential second-order sentence (`Proof.HF`).
* Hardness (`Proof.Hard.hard`), for a fixed linear query: an ordered first-order reduction
  from Exact Cover (`Proof.Hard.ecToWhy'`).
-/

theorem main : MainStatement :=
  ⟨Proof.Red.mem_NP, fun c => ⟨Proof.Hard.param0 c, rfl, Proof.Hard.hard c⟩⟩
