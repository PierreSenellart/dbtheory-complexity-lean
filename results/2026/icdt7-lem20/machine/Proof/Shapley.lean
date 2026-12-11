import Problem
import Mathlib

/-!
# The Shapley value of an item player of weight one

Following the computation (11) of the paper's proof of Lemma 20, but for an item player `p` of
weight `1` instead of the capacity player: the marginal contribution of `p` to a coalition is
`-1` exactly when the coalition contains the capacity player `ℓ + 1` and its items weigh exactly
`d`, and `0` otherwise.
-/

namespace Proof

open Problem Finset

theorem scaledShapley_item (I : Instance) (_hp1 : 1 ≤ I.player) (hpl : I.player ≤ numItems I)
    (hw : weight I I.player = 1) :
    scaledShapley I = -∑ D ∈ ((Icc 1 (numItems I)).erase I.player).powerset.filter
        (fun D => ∑ i ∈ D, weight I i = I.capacity),
      (((D.card + 1).factorial * (numItems I - D.card - 1).factorial : ℕ) : ℤ) := by
  unfold scaledShapley
  set ℓ := numItems I with hℓ
  set p := I.player with hp
  set S := (Icc 1 ℓ).erase p with hS
  have hP : (players I).erase p = insert (ℓ + 1) S := by
    ext x; simp only [players, mem_erase, mem_Icc, mem_insert, S]; omega
  have hnot : ℓ + 1 ∉ S := by simp [S]
  have hcard : (players I).card = ℓ + 1 := by simp [players, ← hℓ]
  rw [hP, sum_powerset_insert hnot, sum_filter, ← sum_neg_distrib]
  have h1 : ∑ C ∈ S.powerset, ((C.card.factorial * ((players I).card - C.card - 1).factorial : ℕ)
      : ℤ) * (nuKnap I (insert p C) - nuKnap I C) = 0 := by
    refine sum_eq_zero fun C hC => ?_
    have hC' : ℓ + 1 ∉ C := fun h => hnot (mem_powerset.mp hC h)
    have hpC : ℓ + 1 ∉ insert p C := by
      simp only [mem_insert, not_or]; exact ⟨by omega, hC'⟩
    simp [nuKnap, ← hℓ, hC', hpC]
  rw [h1, zero_add]
  refine sum_congr rfl fun D hD => ?_
  have hDS := mem_powerset.mp hD
  have hD' : ℓ + 1 ∉ D := fun h => hnot (hDS h)
  have hpD : p ∉ D := fun h => by simpa [S] using hDS h
  have hcardD : (insert (ℓ + 1) D).card = D.card + 1 := card_insert_of_notMem hD'
  have e1 : (insert p (insert (ℓ + 1) D)).erase (ℓ + 1) = insert p D := by
    rw [erase_insert_of_ne (by omega), erase_insert hD']
  have e2 : (insert (ℓ + 1) D).erase (ℓ + 1) = D := erase_insert hD'
  have hsum : ∑ i ∈ insert p D, weight I i = 1 + ∑ i ∈ D, weight I i := by
    rw [sum_insert hpD, hw]
  have hn1 : ℓ + 1 - (D.card + 1) - 1 = ℓ - D.card - 1 := by omega
  simp only [nuKnap, ← hℓ, e1, e2, hsum, hcardD, hcard, hn1, mem_insert, true_or, or_true,
    true_and]
  split_ifs <;> omega

/-- The Shapley sum is bounded: `|scaledShapley I| ≤ 2^(ℓ+1) (ℓ+1)!`. -/
theorem natAbs_scaledShapley_le (I : Instance) :
    (scaledShapley I).natAbs ≤ 2 ^ (numItems I + 1) * (numItems I + 1).factorial := by
  have hcard : (players I).card = numItems I + 1 := by simp [players]
  have key : |scaledShapley I| ≤ ((2 ^ (numItems I + 1) * (numItems I + 1).factorial : ℕ) : ℤ) := by
    unfold scaledShapley
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ C ∈ ((players I).erase I.player).powerset,
        |(((C.card.factorial * ((players I).card - C.card - 1).factorial : ℕ) : ℤ)) *
          (nuKnap I (insert I.player C) - nuKnap I C)| ≤ ((numItems I + 1).factorial : ℤ) := by
      intro C hC
      have hCc : C.card ≤ numItems I + 1 :=
        (card_le_card (mem_powerset.mp hC)).trans ((card_erase_le).trans hcard.le)
      rw [abs_mul]
      have hd : |nuKnap I (insert I.player C) - nuKnap I C| ≤ 1 := by
        unfold nuKnap; split_ifs <;> simp
      have hf : C.card.factorial * ((players I).card - C.card - 1).factorial ≤
          (numItems I + 1).factorial := by
        refine (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)).trans
          (Nat.factorial_le (by omega))
      have hf' : (0 : ℤ) ≤ ((C.card.factorial * ((players I).card - C.card - 1).factorial : ℕ) : ℤ) :=
        by positivity
      rw [abs_of_nonneg hf']
      calc ((C.card.factorial * ((players I).card - C.card - 1).factorial : ℕ) : ℤ) *
            |nuKnap I (insert I.player C) - nuKnap I C|
          ≤ ((C.card.factorial * ((players I).card - C.card - 1).factorial : ℕ) : ℤ) * 1 :=
            mul_le_mul_of_nonneg_left hd hf'
        _ ≤ _ := by rw [mul_one]; exact_mod_cast hf
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    have : ((players I).erase I.player).card ≤ numItems I + 1 :=
      (card_erase_le).trans hcard.le
    have h2 : (2 : ℤ) ^ ((players I).erase I.player).card ≤ 2 ^ (numItems I + 1) :=
      pow_le_pow_right₀ (by norm_num) this
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have := Int.natCast_natAbs (scaledShapley I) ▸ key
  exact_mod_cast this

end Proof
