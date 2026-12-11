import Proof.Instance

namespace Proof

open Finset Problem

theorem kt_two (π₀ π : ℕ → ℕ) :
    kendallTau 2 π₀ π = (if π₀ 0 < π₀ 1 ∧ π 0 > π 1 then 1 else 0) +
      (if π₀ 1 < π₀ 0 ∧ π 1 > π 0 then 1 else 0) := by
  unfold kendallTau
  rw [card_filter, sum_product]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  simp

theorem ham_two (π₀ π : ℕ → ℕ) :
    hamming 2 π₀ π = (if π 0 ≠ π₀ 0 then 1 else 0) + (if π 1 ≠ π₀ 1 then 1 else 0) := by
  unfold hamming
  rw [card_filter]
  simp [sum_range_succ]

variable (ψ : Cslib.Logic.PL.CNF ℕ)

/-- The number of selections summing to the target. -/
abbrev Z : ℕ := #{u : Fin (nums ψ).length → Fin 2 | xs ψ (ext u) = tgt ψ}

theorem card_prec' (m : ℕ) (hm : m = (nums ψ).length + 3) :
    #{u : Fin m → Fin 2 | SB ψ (weightOf u) < SA ψ (weightOf u)} =
      2 ^ (nums ψ).length + Z ψ := by
  subst hm
  exact card_prec ψ

theorem sum_prec (m : ℕ) (hm : m = (nums ψ).length + 3) :
    ∑ u : Fin m → Fin 2, (if SB ψ (weightOf u) < SA ψ (weightOf u) then 1 else 0) =
      2 ^ (nums ψ).length + Z ψ := by
  rw [← card_prec' ψ m hm, card_filter]

theorem pi0_zero {K : ℕ} (hK : 1 ≤ K) (row : ℕ) : pi0 (inst ψ K row) 0 = 1 := by
  unfold pi0
  rw [rank_zero ψ hK, if_neg (not_lt.2 (SA_le_SB_ones ψ))]

theorem pi0_one (row : ℕ) : pi0 (inst ψ 1 row) 1 = 2 := by
  unfold pi0
  rw [rank_K ψ (le_refl 1), if_pos (SA_le_SB_ones ψ)]

theorem piU_zero {K : ℕ} (hK : 1 ≤ K) (row : ℕ) (u : Fin (numCols (inst ψ K row)) → Fin 2) :
    piU (inst ψ K row) u 0 =
      1 + if SB ψ (weightOf u) < SA ψ (weightOf u) then 1 else 0 :=
  rank_zero ψ hK row _

theorem piU_K {K : ℕ} (hK : 1 ≤ K) (row : ℕ) (u : Fin (numCols (inst ψ K row)) → Fin 2) :
    piU (inst ψ K row) u K =
      1 + if SB ψ (weightOf u) < SA ψ (weightOf u) then 0 else K := by
  unfold piU
  rw [rank_K ψ hK]
  by_cases h : SB ψ (weightOf u) < SA ψ (weightOf u)
  · rw [if_neg (not_le.2 h), if_pos h]
  · rw [if_pos (not_lt.1 h), if_neg h]

theorem inst_row (K row : ℕ) : (inst ψ K row).row = row := rfl

theorem count_kendallTau :
    count .kendallTau (inst ψ 1 1) = 2 ^ (nums ψ).length + Z ψ := by
  unfold count
  rw [if_pos (wellFormed_inst ψ (le_refl 1) 1)]
  dsimp only
  rw [numRows_inst]
  rw [← sum_prec ψ _ (numCols_inst ψ (le_refl 1) 1)]
  refine sum_congr rfl fun u _ => ?_
  rw [kt_two, pi0_zero ψ (le_refl 1), pi0_one, piU_zero ψ (le_refl 1),
    piU_K ψ (K := 1) (le_refl 1)]
  split <;> simp

theorem count_hamming :
    count .hamming (inst ψ 1 1) = 2 * (2 ^ (nums ψ).length + Z ψ) := by
  unfold count
  rw [if_pos (wellFormed_inst ψ (le_refl 1) 1)]
  dsimp only
  rw [numRows_inst]
  rw [← sum_prec ψ _ (numCols_inst ψ (le_refl 1) 1), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [ham_two, pi0_zero ψ (le_refl 1), pi0_one, piU_zero ψ (le_refl 1),
    piU_K ψ (K := 1) (le_refl 1)]
  split <;> simp

theorem count_position :
    count .position (inst ψ 1 1) = 2 ^ ((nums ψ).length + 3) + (2 ^ (nums ψ).length + Z ψ) := by
  unfold count
  rw [if_pos (wellFormed_inst ψ (le_refl 1) 1)]
  dsimp only
  rw [if_pos (by rw [numRows_inst, inst_row]; omega), inst_row]
  rw [← sum_prec ψ _ (numCols_inst ψ (le_refl 1) 1)]
  rw [sum_congr rfl fun u _ => piU_zero ψ (le_refl 1) 1 u, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, numCols_inst ψ (le_refl 1),
    smul_eq_mul, mul_one]

theorem count_topK (k : ℕ+) :
    count (.topK k) (inst ψ k (k + 1)) = 2 ^ (nums ψ).length + Z ψ := by
  have hk : 1 ≤ (k : ℕ) := k.pos
  unfold count
  rw [if_pos (wellFormed_inst ψ hk _)]
  dsimp only
  rw [if_pos (by rw [numRows_inst, inst_row]; omega), inst_row,
    Nat.add_sub_cancel, ← card_prec' ψ _ (numCols_inst ψ hk _)]
  congr 1
  refine filter_congr fun u _ => ?_
  rw [piU_K ψ hk]
  split <;> simp_all

end Proof
