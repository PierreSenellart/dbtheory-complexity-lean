import Spec
import Proof.PolyTime
import Proof.Final
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant

/-!
# Proof of Theorem 16

The paper reduces from counting the models of positive CNF formulas, with two queries (the
difference of the effects on two matrices `M₁` and `M₂`, Lemma 17). The library's notion of
hardness (`SharpPMetricHard`) allows one query, and its #P-hard problems are not positive CNF
counting, so the proof here reduces from the 0/1 permanent (`zeroOnePermanent_sharpPMetricComplete`)
with one query, following the paper's mechanism: clause rows with all-zero rows interleaved, so
that a clause row whose columns are all weighted `0` jumps over the zero rows.

* The vertices of the bipartite graph are the clauses (`Proof/Blocks.lean`); the variables are
  blocks of `k = n² + 2` columns: one base block and one pad block per non-neighbour, private to
  each clause, and one slot block per edge, shared by its two endpoints. A set of blocks meeting
  every clause has at least `n` blocks, with equality exactly for perfect matchings
  (`Proof/Cover.lean`); counting weight vectors by the set of blocks containing a one gives the
  permanent as the digit `n` of the model count `S` in base `2^k - 1` (`Proof/Count.lean`).
* `Y` rows (one column each) after the clause rows guarantee that, whenever some `Y` row is
  zeroed, the maximum displacement is exactly `K1` if some clause is falsified and `K2`
  otherwise (`Proof/Value.lean`), for `r^asc_Max`, `r_Sum` and `r_Lex`. The only other weight
  vectors (all `Y` columns `1`) contribute less than `2^p - 1` in total, so the count modulo
  `2^p - 1` separates them (`Proof/Final.lean`), playing the role of the paper's difference of two
  queries.
* `r^dsc_Max` on the reversed matrix is the mirror image of `r^asc_Max`, as in the paper
  (`Proof/Reverse.lean`).
-/

open Cslib.Complexity Turing.MultiTapeTM Thm16

theorem metric_reduction (q : Problem.Param) :
    MetricReducible encBoolTable Spec.enc encNat encNat ZeroOnePermanent (Problem.count q) := by
  cases q with
  | maxAsc =>
    exact ⟨query, post .maxAsc, pt_query, pt_post _,
      fun A => (post_count A .maxAsc (Or.inl rfl)).symm⟩
  | maxDsc =>
    exact ⟨fun A => (query A).reverse, post .maxDsc,
      (ComputableInPolyTime.listReverse _).comp pt_query, pt_post _,
      fun A => (post_count_dsc A).symm⟩
  | sum =>
    exact ⟨query, post .sum, pt_query, pt_post _,
      fun A => (post_count A .sum (Or.inr (Or.inl rfl))).symm⟩
  | lex =>
    exact ⟨query, post .lex, pt_query, pt_post _,
      fun A => (post_count A .lex (Or.inr (Or.inr rfl))).symm⟩

theorem main : MainStatement := fun q =>
  zeroOnePermanent_sharpPMetricComplete.2.trans (metric_reduction q)
