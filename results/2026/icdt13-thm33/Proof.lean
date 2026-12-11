import Spec
import Proof.Member
import Proof.Hard

/-!
# Theorem 3.3: evaluation of restrictor-free GQL queries is NL-complete

* Upper bound (`GQLProof.mem_NL`): every restrictor-free query is translated
  into an FO(TC) sentence over the encoding (the paper's Lemma 1 and Appendix
  B.1: path patterns, output patterns, relational algebra), which is in NL by
  Immerman's normal form and Immerman–Szelepcsényi (`GQLProof.Fml.mem_NL`).
* Lower bound (`GQLProof.reachQ_NL_hard`): a first-order reduction from REACH
  to the Boolean query `(x)⟨0(x)⟩ (→)^{0..∞} (y)⟨1(y)⟩`.
-/

theorem main : MainStatement :=
  ⟨GQLProof.mem_NL, ⟨GQLProof.reachQ, GQLProof.reachQ_NL_hard⟩⟩
