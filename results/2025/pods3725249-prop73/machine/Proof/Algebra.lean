import Mathlib

/-! # The interpolation identities -/

namespace Proof

open Finset Polynomial

/-- `∑ᵢ (-1)^i C(n,i) / (m+i+1) = n! m! / (n+m+1)!` (a Beta integral). -/
theorem alt_sum_inv (n : ℕ) : ∀ m : ℕ,
    ∑ i ∈ range (n + 1), (-1 : ℚ) ^ i * (n.choose i : ℚ) / ((m : ℚ) + i + 1) =
      (n.factorial : ℚ) * m.factorial / (n + m + 1).factorial := by
  induction n with
  | zero =>
    intro m
    simp [Nat.factorial_succ]
    field_simp
  | succ n ih =>
    intro m
    rw [Finset.sum_range_succ']
    have hsplit : ∀ i ∈ range (n + 1),
        (-1 : ℚ) ^ (i + 1) * ((n + 1).choose (i + 1) : ℚ) / ((m : ℚ) + (i + 1 : ℕ) + 1) =
          (-1 : ℚ) ^ (i + 1) * (n.choose (i + 1) : ℚ) / ((m : ℚ) + (i + 1 : ℕ) + 1) -
          (-1 : ℚ) ^ i * (n.choose i : ℚ) / (((m + 1 : ℕ) : ℚ) + i + 1) := by
      intro i _
      rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      push_cast
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ih (m + 1)]
    have h2 : ∑ i ∈ range (n + 1),
        (-1 : ℚ) ^ (i + 1) * (n.choose (i + 1) : ℚ) / ((m : ℚ) + (i + 1 : ℕ) + 1) +
        (-1 : ℚ) ^ 0 * ((n + 1).choose 0 : ℚ) / ((m : ℚ) + (0 : ℕ) + 1) =
        ∑ i ∈ range (n + 1), (-1 : ℚ) ^ i * (n.choose i : ℚ) / ((m : ℚ) + i + 1) := by
      have := Finset.sum_range_succ' (fun i => (-1 : ℚ) ^ i * (n.choose i : ℚ) /
        ((m : ℚ) + i + 1)) (n + 1)
      rw [Finset.sum_range_succ, Nat.choose_succ_self] at this
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero] at this
      rw [this]
      simp
    have h3 := h2
    rw [ih m] at h3
    calc _ = (∑ i ∈ range (n + 1),
          (-1 : ℚ) ^ (i + 1) * (n.choose (i + 1) : ℚ) / ((m : ℚ) + (i + 1 : ℕ) + 1) +
          (-1 : ℚ) ^ 0 * ((n + 1).choose 0 : ℚ) / ((m : ℚ) + (0 : ℕ) + 1)) -
          (n.factorial : ℚ) * (m + 1).factorial / (n + (m + 1) + 1).factorial := by ring
      _ = _ := by
        rw [h3]
        rw [show n + (m + 1) + 1 = (n + m + 1) + 1 by ring,
          show n + 1 + m + 1 = (n + m + 1) + 1 by ring]
        rw [Nat.factorial_succ (n + m + 1), Nat.factorial_succ m, Nat.factorial_succ n]
        push_cast
        field_simp
        ring

/-- An alternating binomial sum of a polynomial of degree `< n` vanishes. -/
theorem alt_sum_ascFactorial (n m c : ℕ) (hm : m < n) :
    ∑ i ∈ range (n + 1), (-1 : ℚ) ^ i * (n.choose i : ℚ) * ((c + i).ascFactorial m : ℚ) = 0 := by
  let P : ℚ[X] := (ascPochhammer ℚ m).comp (X + C (c : ℚ))
  have hdeg : P.natDegree < n := by
    have : P.natDegree = m := by
      simp only [P, natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
    omega
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one] at h
  have heval : ∀ k : ℕ, P.eval (k : ℚ) = ((c + k).ascFactorial m : ℚ) := by
    intro k
    simp only [P, eval_comp, eval_add, eval_X, eval_C]
    rw [show (k : ℚ) + c = ((c + k : ℕ) : ℚ) by push_cast; ring,
      ascPochhammer_nat_eq_natCast_ascFactorial]
  have h2 : ∑ k ∈ range (n + 1), (-1 : ℚ) ^ n * ((-1 : ℚ) ^ k * (n.choose k : ℚ) *
      ((c + k).ascFactorial m : ℚ)) = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [heval, zsmul_eq_mul]
    push_cast
    have : (-1 : ℚ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [this]
    have h1 : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination ((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * ((c + k).ascFactorial m : ℚ)) * h1
  rw [← Finset.mul_sum] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (by norm_num))

theorem inner_lt (n a i : ℕ) (ha : a < n) :
    ((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ) *
      (((2 * n + i - a).factorial : ℚ) / ((n + i).factorial : ℚ)) =
    ((2 * n + 1).factorial : ℚ) * (((n + 2) + i).ascFactorial (n - a - 1) : ℚ) := by
  have h1 := Nat.factorial_mul_ascFactorial (n + i + 1) (n - a - 1)
  rw [show n + i + 1 + (n - a - 1) = 2 * n + i - a by omega,
    show n + i + 1 + 1 = (n + 2) + i by ring, Nat.factorial_succ] at h1
  rw [← h1]
  have hpos : ((n + i).factorial : ℚ) ≠ 0 := by positivity
  have hpos2 : ((n + 1 + i : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem inner_eq (n i : ℕ) :
    ((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ) *
      (((2 * n + i - n).factorial : ℚ) / ((n + i).factorial : ℚ)) =
    ((2 * n + 1).factorial : ℚ) * (1 / ((n : ℚ) + i + 1)) := by
  rw [show 2 * n + i - n = n + i by omega]
  have hpos : ((n + i).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **The recovery identity.** -/
theorem recovery_identity (n : ℕ) (h : ℕ → ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℚ) ^ i * (n.choose i : ℚ) *
      (((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ)) *
      (∑ a ∈ range (n + 1), (h a : ℚ) * (a.factorial : ℚ) *
        (((2 * n + i - a).factorial : ℚ) / ((n + i).factorial : ℚ))) =
    (n.factorial : ℚ) ^ 3 * h n := by
  have hswap : ∀ i ∈ range (n + 1), (-1 : ℚ) ^ i * (n.choose i : ℚ) *
      (((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ)) *
      (∑ a ∈ range (n + 1), (h a : ℚ) * (a.factorial : ℚ) *
        (((2 * n + i - a).factorial : ℚ) / ((n + i).factorial : ℚ))) =
      ∑ a ∈ range (n + 1), (h a : ℚ) * (a.factorial : ℚ) * ((-1 : ℚ) ^ i * (n.choose i : ℚ) *
        ((((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ)) *
          (((2 * n + i - a).factorial : ℚ) / ((n + i).factorial : ℚ)))) := by
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm, Finset.sum_range_succ]
  have hzero : ∀ a ∈ range n, ∑ i ∈ range (n + 1), (h a : ℚ) * (a.factorial : ℚ) *
      ((-1 : ℚ) ^ i * (n.choose i : ℚ) *
        ((((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ)) *
          (((2 * n + i - a).factorial : ℚ) / ((n + i).factorial : ℚ)))) = 0 := by
    intro a ha
    have ha : a < n := Finset.mem_range.mp ha
    rw [← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    have := alt_sum_ascFactorial n (n - a - 1) (n + 2) (by omega)
    rw [← mul_zero ((2 * n + 1).factorial : ℚ), ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_lt n a i ha]
    ring
  rw [Finset.sum_eq_zero hzero, zero_add, ← Finset.mul_sum]
  have hinner : ∑ i ∈ range (n + 1), (-1 : ℚ) ^ i * (n.choose i : ℚ) *
      ((((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ)) *
        (((2 * n + i - n).factorial : ℚ) / ((n + i).factorial : ℚ))) =
      (n.factorial : ℚ) * n.factorial := by
    have := alt_sum_inv n n
    have hf : ((2 * n + 1).factorial : ℚ) ≠ 0 := by positivity
    calc _ = ((2 * n + 1).factorial : ℚ) * ∑ i ∈ range (n + 1),
          (-1 : ℚ) ^ i * (n.choose i : ℚ) / ((n : ℚ) + i + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_eq]
            ring
      _ = _ := by
            rw [this, show n + n + 1 = 2 * n + 1 by ring]
            field_simp
  rw [hinner]
  ring

end Proof
