import Mathlib

/-!
# Bits of cell numbers
-/

namespace PartB

theorem testBit_two_pow (i j : ℕ) : (2 ^ i).testBit j = decide (j = i) := by
  rw [Nat.testBit_two_pow]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem eq_of_testBit_lt {N v v' : ℕ} (hv : v < 2 ^ N) (hv' : v' < 2 ^ N)
    (h : ∀ o < N, v.testBit o = v'.testBit o) : v = v' := by
  apply Nat.eq_of_testBit_eq
  intro o
  by_cases ho : o < N
  · exact h o ho
  · have h1 : v < 2 ^ o := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : v' < 2 ^ o := lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem testBit_two_pow_sub_one_lt {N o : ℕ} (ho : o < N) : (2 ^ N - 1).testBit o = true := by
  rw [Nat.testBit_two_pow_sub_one]; simp [ho]

theorem eq_two_pow_sub_one {N v : ℕ} (hv : v < 2 ^ N) (h : ∀ o < N, v.testBit o = true) :
    v = 2 ^ N - 1 :=
  eq_of_testBit_lt hv (by have := Nat.two_pow_pos N; omega)
    (fun o ho => by rw [h o ho, testBit_two_pow_sub_one_lt ho])

/-- Bits of a successor, from the lowest zero bit `i`. -/
theorem testBit_succ_of_lowest_zero {v i : ℕ} (h1 : ∀ o < i, v.testBit o = true)
    (h2 : v.testBit i = false) (j : ℕ) :
    (v + 1).testBit j = if j < i then false else if j = i then true else v.testBit j := by
  have hb : v % 2 ^ (i + 1) = 2 ^ i - 1 := by
    apply Nat.eq_of_testBit_eq
    intro o
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases ho : o < i
    · simp [ho, h1 o ho, show o < i + 1 by omega]
    · by_cases ho' : o = i
      · subst ho'; simp [h2]
      · simp [ho, show ¬ o < i + 1 by omega]
  have hv : v = 2 ^ (i + 1) * (v / 2 ^ (i + 1)) + (2 ^ i - 1) := by
    have := Nat.div_add_mod v (2 ^ (i + 1)); omega
  have hpos := Nat.two_pow_pos i
  have hv1 : v + 1 = 2 ^ (i + 1) * (v / 2 ^ (i + 1)) + 2 ^ i := by omega
  have hlt : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt' : 2 ^ i - 1 < 2 ^ (i + 1) := by omega
  rw [hv1, Nat.testBit_two_pow_mul_add _ hlt, testBit_two_pow]
  by_cases hj : j < i
  · simp [hj, show j < i + 1 by omega, show j ≠ i by omega]
  · by_cases hj' : j = i
    · subst hj'; simp
    · have : v.testBit j = (v / 2 ^ (i + 1)).testBit (j - (i + 1)) := by
        conv_lhs => rw [hv]
        rw [Nat.testBit_two_pow_mul_add _ hlt']
        simp [show ¬ j < i + 1 by omega]
      simp [hj, hj', show ¬ j < i + 1 by omega, this]

/-- The lowest zero bit of a number below `2 ^ N - 1`. -/
theorem exists_lowest_zero {N v : ℕ} (hv : v < 2 ^ N) (hne : v ≠ 2 ^ N - 1) :
    ∃ i < N, (∀ o < i, v.testBit o = true) ∧ v.testBit i = false := by
  by_contra hc
  push Not at hc
  apply hne
  apply eq_two_pow_sub_one hv
  intro o ho
  induction o using Nat.strong_induction_on with
  | _ o ih =>
    by_contra h
    simp only [Bool.not_eq_true] at h
    exact absurd h (by simp [hc o ho (fun o' ho' => ih o' ho' (by omega))])

end PartB
