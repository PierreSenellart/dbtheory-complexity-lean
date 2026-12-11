import Spec
import Proof.Hard
import Proof.Member

/-!
# Theorem 3.6 (1): `WhyMultiplicity_ALL[C]` is NP-complete in data complexity, C ∈ {Dat, LDat}

* Membership (`Proof.Mem.membership`): for every Datalog query `Q`, a certificate lists ground rule
  instances with binary multiplicities (the guessed hyperedges `E'` with numbers `n_e` of the
  algorithm `ALLWhyMult[Q]`, Section 5.1); the check verifies the degree balance and the
  reachability from `R(t̄)`, and the combinatorial characterization (`Proof.Forest.exists_forest`,
  the analogue of Lemma 5.1) turns an accepted certificate into a proof tree. Conversely a proof
  tree, after removing redundant repetitions (`Proof.Forest.exists_good`), yields a certificate of
  polynomial length (the analogue of Lemma 5.2).
* Hardness (`Proof.Hard.hardness`): a fixed linear Datalog query to which subset sum (with binary
  numbers) reduces; the same query witnesses hardness for both classes.
-/

theorem main : MainStatement := ⟨Proof.Mem.membership, Proof.Hard.hardness⟩
