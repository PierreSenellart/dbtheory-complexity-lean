import Mathlib

/-!
# Binomial identities used to invert the Shapley values
-/

set_option linter.deprecated false

namespace Proof

open Finset Polynomial

theorem sum_alt1 (n k : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ (i - k) * (n.choose i) * (i.choose k) =
      if n = k then 1 else 0 := by
  by_cases hk : k ≤ n
  · obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
    rw [show k + t + 1 = k + (t + 1) by ring, Finset.sum_range_add]
    have h0 : ∑ i ∈ range k, (-1 : ℤ) ^ (i - k) * ((k + t).choose i) * (i.choose k) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp [Nat.choose_eq_zero_of_lt hi]
    rw [h0, zero_add]
    have h1 : ∀ s ∈ range (t + 1), (-1 : ℤ) ^ (k + s - k) * ((k + t).choose (k + s)) *
        ((k + s).choose k) = ((k + t).choose k : ℤ) * ((-1) ^ s * (t.choose s)) := by
      intro s _
      have := Nat.choose_mul (n := k + t) (k := k + s) (s := k) (by omega)
      rw [show k + s - k = s by omega]
      rw [show k + t - k = t by omega, show k + s - k = s by omega] at this
      rw [mul_assoc, ← Nat.cast_mul, this]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Int.alternating_sum_range_choose]
    by_cases ht : t = 0
    · subst ht; simp
    · simp [ht]
  · push_neg at hk
    rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (show i < k by omega)]

theorem sum_alt2 (n k : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose i) * (i.choose k) =
      if n = k then 1 else 0 := by
  have h : ∀ i ∈ range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose i) * (i.choose k) =
      (-1 : ℤ) ^ (n - k) * ((-1 : ℤ) ^ (i - k) * (n.choose i) * (i.choose k)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hik : k ≤ i
    · have : (-1 : ℤ) ^ (n - k) = (-1) ^ (n - i) * (-1) ^ (i - k) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      have hsq : ((-1 : ℤ) ^ (i - k)) * ((-1 : ℤ) ^ (i - k)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination ((-1 : ℤ) ^ (n - i) * (n.choose i) * (i.choose k)) * hsq.symm
    · push_neg at hik
      simp [Nat.choose_eq_zero_of_lt hik]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, sum_alt1]
  split_ifs with hnk
  · subst hnk; simp
  · simp

theorem add_choose_self_eq (j M : ℕ) :
    (j + M).choose j = ∑ t ∈ range (j + 1), j.choose t * M.choose t := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  simp only
  rw [show j + 1 - 1 - t = j - t by omega, show j - (j - t) = t by omega,
    Nat.choose_symm (by omega)]

/-- Extending a range by terms that vanish. -/
theorem sum_range_extend {f : ℕ → ℤ} {n N : ℕ} (hnN : n ≤ N) (hf : ∀ i, n < i → f i = 0) :
    ∑ i ∈ range (N + 1), f i = ∑ i ∈ range (n + 1), f i := by
  symm
  refine Finset.sum_subset (fun i hi => ?_) (fun i hi hi' => ?_)
  · simp only [Finset.mem_range] at hi ⊢; omega
  · simp only [Finset.mem_range] at hi hi'
    exact hf i (by omega)

/-- **Inversion of the symmetric Pascal matrix.** -/
theorem pascal_inv (L : ℕ) (d G : ℕ → ℤ)
    (hG : ∀ M ≤ L, G M = ∑ j ∈ range (L + 1), d j * ((j + M).choose j : ℤ))
    (j : ℕ) (hj : j ≤ L) :
    d j = ∑ i ∈ range (L + 1), (-1 : ℤ) ^ (i - j) * (i.choose j) *
      ∑ M ∈ range (i + 1), (-1 : ℤ) ^ (i - M) * (i.choose M) * G M := by
  have hinner : ∀ i ≤ L, ∑ M ∈ range (i + 1), (-1 : ℤ) ^ (i - M) * (i.choose M) * G M =
      ∑ j' ∈ range (L + 1), d j' * (j'.choose i) := by
    intro i hi
    have step : ∀ M ∈ range (i + 1), (-1 : ℤ) ^ (i - M) * (i.choose M) * G M =
        ∑ j' ∈ range (L + 1), d j' * ∑ t ∈ range (L + 1),
          (j'.choose t : ℤ) * ((-1 : ℤ) ^ (i - M) * (i.choose M) * (M.choose t)) := by
      intro M hM
      rw [Finset.mem_range] at hM
      rw [hG M (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      rw [Finset.mem_range] at hj'
      rw [add_choose_self_eq]
      push_cast
      rw [← sum_range_extend (f := fun t => (j'.choose t : ℤ) * (M.choose t)) (n := j') (N := L)
        (by omega) (fun t ht => by simp [Nat.choose_eq_zero_of_lt ht])]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [Finset.sum_congr rfl step]
    rw [Finset.sum_comm (s := range (i + 1)) (t := range (L + 1))]
    refine Finset.sum_congr rfl fun j' hj' => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    have : ∀ t ∈ range (L + 1), ∑ M ∈ range (i + 1),
        (j'.choose t : ℤ) * ((-1 : ℤ) ^ (i - M) * (i.choose M) * (M.choose t)) =
        (j'.choose t : ℤ) * if i = t then 1 else 0 := by
      intro t _
      rw [← Finset.mul_sum, sum_alt2]
    rw [Finset.sum_congr rfl this]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    rw [if_pos (by omega)]
  have step2 : ∀ i ∈ range (L + 1), (-1 : ℤ) ^ (i - j) * (i.choose j) *
      ∑ M ∈ range (i + 1), (-1 : ℤ) ^ (i - M) * (i.choose M) * G M =
      ∑ j' ∈ range (L + 1), d j' * ((-1 : ℤ) ^ (i - j) * (j'.choose i) * (i.choose j)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hinner i (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    ring
  rw [Finset.sum_congr rfl step2, Finset.sum_comm]
  have step3 : ∀ j' ∈ range (L + 1), ∑ i ∈ range (L + 1),
      d j' * ((-1 : ℤ) ^ (i - j) * (j'.choose i) * (i.choose j)) =
      d j' * if j' = j then 1 else 0 := by
    intro j' hj'
    rw [Finset.mem_range] at hj'
    rw [← Finset.mul_sum, sum_range_extend (n := j') (by omega), sum_alt1]
    intro i hi
    simp [Nat.choose_eq_zero_of_lt hi]
  rw [Finset.sum_congr rfl step3]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  rw [if_pos (by omega)]

theorem coeff_X_sub_one_pow (n e : ℕ) :
    (((X : ℤ[X]) - 1) ^ n).coeff e = (n.choose e : ℤ) * (-1) ^ (n - e) := by
  have : (X : ℤ[X]) - 1 = X + C (-1) := by simp [sub_eq_add_neg]
  rw [this, coeff_X_add_C_pow]
  ring

/-- The contribution of one set of literals to the final linear combination. -/
theorem T_term (x F v : ℕ) (hx : x ≤ 2 * v) (hF : F = 0 ∨ 2 * v < F) :
    ∑ e ∈ range (2 * v + 1), (e.choose v : ℤ) *
      ∑ y ∈ range (F + 1), (F.choose y : ℤ) * ((x + y).choose e) * (-1) ^ (x + y - e) =
      if F = 0 ∧ x = v then 1 else 0 := by
  have hcoeff : ∀ e, ∑ y ∈ range (F + 1), (F.choose y : ℤ) * ((x + y).choose e) *
      (-1) ^ (x + y - e) = ((((X : ℤ[X]) - 1) ^ x * X ^ F)).coeff e := by
    intro e
    have hX : (X : ℤ[X]) ^ F = ∑ y ∈ range (F + 1), ((X - 1) ^ y * 1 ^ (F - y) *
        (F.choose y : ℤ[X])) := by
      rw [← add_pow]; simp
    rw [hX, Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [one_pow, mul_one, ← mul_assoc, ← pow_add, ← Polynomial.C_eq_natCast, coeff_mul_C,
      coeff_X_sub_one_pow]
    ring
  simp only [hcoeff]
  rcases hF with rfl | hF
  · simp only [pow_zero, mul_one, coeff_X_sub_one_pow, true_and]
    rw [sum_range_extend (n := x) hx]
    · have := sum_alt2 x v
      rw [← this]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    · intro e he
      simp [Nat.choose_eq_zero_of_lt he]
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [Finset.mem_range] at he
    rw [mul_comm ((X - 1) ^ x), coeff_X_pow_mul', if_neg (by omega), mul_zero]

end Proof
