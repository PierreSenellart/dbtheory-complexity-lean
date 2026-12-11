import Spec
import Proof.NP
import Proof.Hard

/-!
# Theorem 4.6, item 1 of Comer and Tannen: `MA^PJ_bound` is NP-complete

* Membership (`MAProof.mem_NP`), for every schema: a yes-instance is witnessed by an assignment of
  the query variables, with values among the constants of the input (or `0`), under which the
  head is the requested tuple and at most `k` body images are missing from the database
  (`MAProof.isYes_iff`); the verifier is certified polynomial-time (`MAProof.check_poly`).
* Hardness (`MAProof.npHard`), for the schema with one unary and one binary symbol: following the
  paper, `Eval^PJ` (NP-hard by the reduction from 3-colorability) reduces to `MA^PJ_bound` by
  `⟨Q, I, a⟩ ↦ ⟨Q, I, a, 0⟩` (Proposition 3.3); the composite reduction is `MAProof.red`.
-/

theorem main : MainStatement :=
  ⟨MAProof.mem_NP, ⟨MAProof.sig₀, MAProof.npHard⟩⟩
