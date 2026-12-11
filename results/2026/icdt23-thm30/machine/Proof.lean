import Spec
import Proof.NP
import Proof.Reduction

/-!
# Theorem 30 (Oriol, ICDT 2026)

* Membership in NP for every bound `k` (`Problem.isYes_mem_NP`): the verifier checks that the
  query is safe with at most one negated atom `n`, that at most `k` positive atoms can unify with
  `n`, and, for each of the at most `2^k` choices of such atoms, computes the most general
  unfolding of the tgd `pos → n` and checks a certificate homomorphism from the query into it
  (or that its head is in its body). Correctness is the characterisation `Problem.charact` of
  `CQ¹¬_HT` membership, proved from Definition 4 through the closure of `F ∪ T(F)` under the tgd.
* NP-hardness for `k = 1` (`Problem.isYes_one_npHard`), by a reduction from 3-colourability.
-/

theorem main : MainStatement :=
  ⟨Problem.isYes_mem_NP, ⟨1, Problem.isYes_one_npHard⟩⟩
