import Spec
import Proof.Reduction

/-!
# Proof of Corollary 6: MCS Counting is #P-complete, even on binary strings

* Membership (`MCSProof.count_mem_SharpP`): a certificate is an MCS, checked by testing that it
  is a common subsequence and that no one-symbol insertion is.
* Hardness (`MCSProof.metricReducible_SharpSAT_count`): following the paper (Section 4,
  Theorem 1.2 and Corollary 6), the MCSs of the binary strings `S(H)` of a hypergraph `H` are
  `(01)^{|V|-1}` and one string per maximal independent set of `H` (`MCSProof.count_inst`). The
  paper takes the #P-hardness of counting maximal independent sets from the literature; here it
  is derived from #SAT (`Cslib.Complexity.CookLevin.SharpSAT_sharpPHard`) through a gadget
  hypergraph whose maximal independent sets, after pairing, count the satisfying assignments
  modulo `2^(m+1)` (`MCSProof.card_indep_mod`, `MCSProof.card_maxIndep_PH`). The answer is
  recovered as `(count - 1) mod 2^(m+1)`, which makes this a metric (one-query) reduction.
-/

theorem main : MainStatement :=
  ⟨MCSProof.count_mem_SharpP,
    Cslib.Complexity.SharpPMetricHard.trans
      Cslib.Complexity.CookLevin.SharpSAT_sharpPHard.sharpPMetricHard
      MCSProof.metricReducible_SharpSAT_count⟩
