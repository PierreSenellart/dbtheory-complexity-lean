import Mathlib

/-!
# The arithmetic of the gadget
-/

namespace ThmNine

theorem arith {W T s z1 z2 N r2 r3 r4 : ℕ} (hN : 1 ≤ N) (hs : s ≤ N) (hz1 : z1 ≤ N)
    (hz2 : z2 ≤ N) (h2 : N ≤ r2) (h3 : r2 + N ≤ r3) (h4 : r3 + N ≤ r4) (hW : s = 0 → W = 0)
    (b : Bool) :
    (2 * (W : ℚ) + ((z1 : ℚ) * (1 / 2 ^ r2) + ((z2 : ℚ) * (1 / 2 ^ r2) +
        if b then -1 / 2 ^ r3 else 0)) ≤
      (s : ℚ) * (-1 / 2 ^ r4) + (0 + (0 + if b then 2 * (T : ℚ) else 0))) ↔
      (if b then (W < T ∨ (W = T ∧ z1 = 0 ∧ z2 = 0)) else (s = 0 ∧ z1 = 0 ∧ z2 = 0)) := by
  set ρ : ℚ := 1 / 2 ^ r2 with hρ
  set c : ℚ := 1 / 2 ^ r3 with hc
  set η : ℚ := 1 / 2 ^ r4 with hη
  have hρp : 0 < ρ := by positivity
  have hcp : 0 < c := by positivity
  have hηp : 0 < η := by positivity
  have hNlt : N < 2 ^ N := Nat.lt_two_pow_self
  -- η N ≤ c
  have hηN : (N : ℚ) * η ≤ c := by
    have hnat : N * 2 ^ r3 ≤ 1 * 2 ^ r4 := by
      calc N * 2 ^ r3 ≤ 2 ^ N * 2 ^ r3 := Nat.mul_le_mul_right _ hNlt.le
        _ = 2 ^ (r3 + N) := by rw [pow_add, mul_comm]
        _ ≤ 2 ^ r4 := Nat.pow_le_pow_right (by norm_num) h4
        _ = 1 * 2 ^ r4 := (one_mul _).symm
    rw [hη, hc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hnat
  have hcρ : c < ρ := by
    rw [hc, hρ, one_div_lt_one_div (by positivity) (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hρN : (N : ℚ) * ρ ≤ 1 := by
    have hnat : N ≤ 2 ^ r2 :=
      hNlt.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
    rw [hρ, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hnat
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hsη : (s : ℚ) * η ≤ c :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hηp.le) hηN
  have hz1ρ : (z1 : ℚ) * ρ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hz1) hρp.le) hρN
  have hz2ρ : (z2 : ℚ) * ρ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hz2) hρp.le) hρN
  have hpos : ∀ z : ℕ, z ≠ 0 → ρ ≤ (z : ℚ) * ρ := fun z hz => by
    have : (1 : ℚ) ≤ z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    nlinarith
  have hsη0 : 0 ≤ (s : ℚ) * η := by positivity
  have hz1ρ0 : 0 ≤ (z1 : ℚ) * ρ := by positivity
  have hz2ρ0 : 0 ≤ (z2 : ℚ) * ρ := by positivity
  have hW0 : (0 : ℚ) ≤ W := by positivity
  have hneg : (s : ℚ) * (-1 / 2 ^ r4) = -((s : ℚ) * η) := by rw [hη]; ring
  have hnegc : (-1 / 2 ^ r3 : ℚ) = -c := by rw [hc]; ring
  rw [hneg]
  cases b
  · simp only [Bool.false_eq_true, if_false, add_zero]
    constructor
    · intro h
      have hs0 : s = 0 := by
        by_contra hs0
        have : (1 : ℚ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs0
        nlinarith
      refine ⟨hs0, ?_, ?_⟩
      · by_contra hz; have := hpos z1 hz; linarith
      · by_contra hz; have := hpos z2 hz; linarith
    · rintro ⟨hs0, hz1', hz2'⟩
      rw [hW hs0, hs0, hz1', hz2']; simp
  · simp only [if_true, hnegc, zero_add]
    constructor
    · intro h
      rcases lt_trichotomy W T with hlt | heq | hgt
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_, ?_⟩
        · by_contra hz; have := hpos z1 hz; rw [heq] at h; linarith
        · by_contra hz; have := hpos z2 hz; rw [heq] at h; linarith
      · have : (T : ℚ) + 1 ≤ W := by exact_mod_cast hgt
        linarith
    · rintro (hlt | ⟨heq, hz1', hz2'⟩)
      · have : (W : ℚ) + 1 ≤ T := by exact_mod_cast hlt
        linarith
      · rw [heq, hz1', hz2']; simp only [Nat.cast_zero, zero_mul]; linarith

end ThmNine
