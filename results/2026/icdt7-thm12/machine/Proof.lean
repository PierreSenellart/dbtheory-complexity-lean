import Spec
import Proof.PolyTime
import Proof.Count

/-!
# Proof of Theorem 12 (`MainStatement`)

Following the paper (Lemma 14 and the proof of Theorem 12), the satisfying assignments of a
positive CNF formula are the weight vectors that put a zero row in the top `k`: for `r^asc_Max`,
`r_Sum` and `r_Lex`, the clause rows come first and the zero row of interest last, with `k = 1`;
for `r^dsc_Max`, the zero row of interest comes first, and it is in the top `k = ℓ` exactly when
some clause is falsified (the complement step of the paper's proof).

The paper starts from counting satisfying assignments of positive CNF formulas, which is not in the
library. We start from `#SAT` (`SharpSAT_sharpPHard`) and reduce it to the positive case with one
query: each variable `x_j` becomes two variables `p_j` (for `x_j`) and `q_j` (for `¬x_j`) with the
clause `p_j ∨ q_j`, and `t = n + 1` auxiliary variables `y_{j,s}` with clauses `p_j ∨ y_{j,s}`
and `q_j ∨ y_{j,s}`. An assignment with `p_j = q_j = 1` leaves the block `y_j` free (`2 ^ t`
extensions), any other one forces it to ones; so the number of models of the positive formula is
`#SAT(φ)` modulo `2 ^ t`, and `#SAT(φ) ≤ 2 ^ n < 2 ^ t` (`Thm12.card_pu_mod`).
-/

open Cslib.Complexity Cslib.Complexity.CookLevin Cslib.Logic.PL Turing.MultiTapeTM

namespace Thm12

theorem length_posRows_mem (φ : CNF ℕ) : ∀ t ∈ posRows φ, t.length = mcols φ := by
  intro t ht
  obtain ⟨S, -, rfl⟩ := List.mem_map.1 ht
  exact length_rowOf _ _

theorem hitsRow_posRows (φ : CNF ℕ) (u : Fin (mcols φ) → Bool) :
    (∀ t ∈ posRows φ, HitsRow (mcols φ) u t) ↔ Pu φ u := by
  unfold posRows Pu
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun S _ => ?_
  unfold HitsRow Hits
  refine exists_congr fun j => ?_
  rw [getD_rowOf _ _ j.2]
  simp

theorem card_hitsRow (φ : CNF ℕ) :
    (Finset.univ.filter fun u : Fin (mcols φ) → Bool => ∀ t ∈ posRows φ, HitsRow (mcols φ) u t).card =
      (Finset.univ.filter (Pu φ)).card := by
  congr 1
  exact Finset.filter_congr fun u _ => hitsRow_posRows φ u

theorem count_asc (r : Problem.Param) (hr : r ≠ .maxDsc) (φ : CNF ℕ) :
    Problem.count r (instAsc φ) = (Finset.univ.filter (Pu φ)).card := by
  rw [show instAsc φ = instA (mcols φ) (posRows φ) from rfl,
    count_instA r hr _ _ (length_posRows_mem φ), card_hitsRow]

theorem count_dsc (φ : CNF ℕ) :
    Problem.count .maxDsc (instDsc φ) = 2 ^ mcols φ - (Finset.univ.filter (Pu φ)).card := by
  rw [show instDsc φ = instD (mcols φ) (posRows φ) from rfl,
    count_instD _ _ (length_posRows_mem φ), card_hitsRow]

theorem metricReducible_asc (r : Problem.Param) (hr : r ≠ .maxDsc) :
    MetricReducible encCNF Spec.enc encNat encNat SharpSAT (Problem.count r) :=
  ⟨instAsc, postAsc, pt_instAsc, pt_postAsc, fun φ => by
    rw [postAsc, count_asc r hr, card_pu_mod]⟩

theorem metricReducible_dsc :
    MetricReducible encCNF Spec.enc encNat encNat SharpSAT (Problem.count .maxDsc) :=
  ⟨instDsc, postDsc, pt_instDsc, pt_postDsc, fun φ => by
    have hle : (Finset.univ.filter (Pu φ)).card ≤ 2 ^ mcols φ := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp
    simp only [postDsc]
    rw [count_dsc, Nat.sub_sub_self hle, card_pu_mod]⟩

end Thm12

theorem main : MainStatement := by
  intro q
  refine SharpSAT_sharpPHard.sharpPMetricHard.trans ?_
  cases q with
  | maxDsc => exact Thm12.metricReducible_dsc
  | maxAsc => exact Thm12.metricReducible_asc _ (by decide)
  | sum => exact Thm12.metricReducible_asc _ (by decide)
  | lex => exact Thm12.metricReducible_asc _ (by decide)
