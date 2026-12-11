import Mathlib
import CslibFrontier.Foundations.Data.Matrix.TotallyRegular

/-! Algebraic lemmas: the moment functional and the Hilbert system. -/

namespace Proof

open Polynomial Matrix

/-- The moment functional `P ↦ ∫₀¹ P`, defined on coefficients. -/
noncomputable def ilin : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun j => (1 / ((j : ℚ) + 1)) • LinearMap.id

lemma ilin_X_pow (j : ℕ) : ilin (X ^ j) = 1 / ((j : ℚ) + 1) := by
  simp [ilin, Polynomial.lsum_apply, X_pow_eq_monomial, Polynomial.sum_monomial_index]

lemma ilin_C_mul_X_pow (c : ℚ) (j : ℕ) : ilin (C c * X ^ j) = c / ((j : ℚ) + 1) := by
  rw [← smul_eq_C_mul, map_smul, ilin_X_pow]; simp [div_eq_mul_inv]

/-- The Beta integral `∫₀¹ (1-x)^k x^l = k! l! / (k+l+1)!`. -/
lemma ilin_beta (k l : ℕ) :
    ilin ((1 - X) ^ k * X ^ l) =
      (k.factorial * l.factorial : ℚ) / ((k + l + 1).factorial : ℚ) := by
  induction k generalizing l with
  | zero =>
    simp only [pow_zero, one_mul, ilin_X_pow, Nat.factorial_zero, Nat.cast_one, zero_add]
    rw [Nat.factorial_succ]; push_cast
    field_simp
  | succ k ih =>
    have h : (1 - X : ℚ[X]) ^ (k + 1) * X ^ l = (1 - X) ^ k * X ^ l - (1 - X) ^ k * X ^ (l + 1) := by
      ring
    rw [h, map_sub, ih, ih]
    have e1 : k + (l + 1) + 1 = k + l + 1 + 1 := by ring
    have e2 : k + 1 + l + 1 = k + l + 1 + 1 := by ring
    rw [e1, e2, Nat.factorial_succ (k + l + 1), Nat.factorial_succ k, Nat.factorial_succ l]
    push_cast
    have hf : ((k + l + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

/-- Moments of a polynomial of degree at most `D`. -/
lemma ilin_X_pow_mul (m D : ℕ) (J : ℚ[X]) (hJ : J.natDegree ≤ D) :
    ilin (X ^ m * J) = ∑ j ∈ Finset.range (D + 1), J.coeff j / ((m + j : ℕ) + 1 : ℚ) := by
  conv_lhs => rw [J.as_sum_range' (D + 1) (by omega)]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [X_pow_mul_monomial, ← C_mul_X_pow_eq_monomial, ilin_C_mul_X_pow, Nat.add_comm j m]

/-- The Hilbert system `∑ⱼ xⱼ / (m + j + 1) = 0` (`m ≤ D`) has only the trivial solution. -/
lemma hilbert_unique (D : ℕ) (x : ℕ → ℚ)
    (h : ∀ m ≤ D, ∑ j ∈ Finset.range (D + 1), x j / ((m + j : ℕ) + 1 : ℚ) = 0) :
    ∀ j ≤ D, x j = 0 := by
  classical
  let M : Matrix (Fin (D + 1)) (Fin (D + 1)) ℚ :=
    Matrix.cauchy (fun i : Fin (D + 1) => ((i : ℕ) : ℚ)) fun j => -(((j : ℕ) : ℚ) + 1)
  have hdet : M.det ≠ 0 := by
    apply Matrix.det_cauchy_ne_zero
    · intro a b hab
      have : ((a : ℕ) : ℚ) = ((b : ℕ) : ℚ) := hab
      exact Fin.ext (by exact_mod_cast this)
    · intro a b hab
      have : ((a : ℕ) : ℚ) = ((b : ℕ) : ℚ) := by linarith [hab]
      exact Fin.ext (by exact_mod_cast this)
    · intro i j
      have : (0 : ℚ) ≤ ((i : ℕ) : ℚ) := by positivity
      have : (0 : ℚ) ≤ ((j : ℕ) : ℚ) := by positivity
      intro hc; linarith
  let v : Fin (D + 1) → ℚ := fun j => x j
  have hv : M *ᵥ v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.cauchy, Matrix.of_apply, Pi.zero_apply, v]
    have := h i (by omega)
    rw [Finset.sum_range (fun j => x j / (((i : ℕ) + j : ℕ) + 1 : ℚ))] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [sub_neg_eq_add, ← add_assoc, div_eq_mul_inv, mul_comm]
  have := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  intro j hj
  exact congrFun this ⟨j, by omega⟩

end Proof
