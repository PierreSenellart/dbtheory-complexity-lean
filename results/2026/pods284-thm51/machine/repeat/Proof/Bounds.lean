import Proof.Post

/-!
# Bounds on the Shapley values of the constructions
-/

open Finset

namespace Problem

theorem shapCoeff_nonneg (k N : ℕ) : 0 ≤ shapCoeff k N := by unfold shapCoeff; positivity

theorem shapCoeff_le_one (k N : ℕ) (hk : k < N) : shapCoeff k N ≤ 1 := by
  unfold shapCoeff
  rw [div_le_one (by positivity)]
  have h1 : k.factorial * (N - k - 1).factorial ≤ (k + (N - k - 1)).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k (N - k - 1))
  have h2 : (k + (N - k - 1)).factorial ≤ N.factorial := Nat.factorial_le (by omega)
  exact_mod_cast h1.trans h2

theorem shapCoeff_mul_factorial (k N : ℕ) :
    shapCoeff k N * N.factorial = ((k.factorial * (N - k - 1).factorial : ℕ) : ℚ) := by
  unfold shapCoeff
  have : (N.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem factorial_le_two_pow (N : ℕ) : N.factorial ≤ 2 ^ (N * N) := by
  calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
    _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
    _ = 2 ^ (N * N) := by rw [← pow_mul]

/-- Integrality and size of `Σ_k shapCoeff k N c_k` for natural numbers `c_k`. -/
theorem shap_sum_props (K N : ℕ) (hKN : K < N) (c : ℕ → ℕ) :
    (∃ z : ℤ, (∑ k ∈ range (K + 1), shapCoeff k N * (c k : ℚ)) * N.factorial = z) ∧
      0 ≤ ∑ k ∈ range (K + 1), shapCoeff k N * (c k : ℚ) ∧
      ∑ k ∈ range (K + 1), shapCoeff k N * (c k : ℚ) ≤ ∑ k ∈ range (K + 1), (c k : ℚ) := by
  refine ⟨⟨∑ k ∈ range (K + 1), ((k.factorial * (N - k - 1).factorial * c k : ℕ) : ℤ), ?_⟩, ?_, ?_⟩
  · rw [sum_mul]
    push_cast
    apply sum_congr rfl
    intro k _
    rw [mul_right_comm, shapCoeff_mul_factorial]
    push_cast; ring
  · exact sum_nonneg fun k _ => mul_nonneg (shapCoeff_nonneg _ _) (by positivity)
  · apply sum_le_sum
    intro k hk
    have := shapCoeff_le_one k N (by have := mem_range.1 hk; omega)
    calc shapCoeff k N * (c k : ℚ) ≤ 1 * (c k : ℚ) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = c k := one_mul _

theorem coverCount_le (A : List (List Bool)) (k : ℕ) :
    coverCount A k ≤ (edges A).card.choose k := by
  unfold coverCount
  rw [← card_powersetCard]
  exact card_filter_le _ _

theorem sum_coverCount_le (A : List (List Bool)) :
    ∑ k ∈ range ((edges A).card + 1), (coverCount A k : ℚ) ≤ 2 ^ (edges A).card := by
  have : ∑ k ∈ range ((edges A).card + 1), (coverCount A k : ℚ) ≤
      ∑ k ∈ range ((edges A).card + 1), (((edges A).card.choose k : ℕ) : ℚ) :=
    sum_le_sum fun k _ => by exact_mod_cast coverCount_le A k
  refine this.trans ?_
  rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl

end Problem
