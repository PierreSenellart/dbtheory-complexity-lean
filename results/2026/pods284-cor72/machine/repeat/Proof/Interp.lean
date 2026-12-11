import Mathlib

/-!
# Recovering a signed count from Shapley-type sums by Lagrange extrapolation

For `0 ≤ k ≤ N`, `∑_{r=0}^{N} κ_r · k! (N + r - k)! / (N + r + 1)! = (-1)^k`
(`sum_kappa_mul_wt`), where `κ_r` is built from the Lagrange coefficients of the nodes
`0, …, N` at the point `-(N+1)`. The function `r ↦ k! (r + N - k)! / r!` is a polynomial of
degree `N - k` in `r`, with value `(-1)^(N-k) N!` at `r = -(N+1)`.
-/

namespace Problem

open Finset Polynomial

/-- The nodes other than `r`. -/
def lagNodes (N r : ℕ) : List ℕ := (List.range (N + 1)).filter (· ≠ r)

/-- Numerator of the Lagrange coefficient of node `r` at `-(N+1)`. -/
def lagNum (N r : ℕ) : ℤ := ((lagNodes N r).map fun s : ℕ => -((N : ℤ) + 1) - (s : ℤ)).prod

/-- Denominator of the Lagrange coefficient of node `r` at `-(N+1)`. -/
def lagDen (N r : ℕ) : ℤ := ((lagNodes N r).map fun s : ℕ => (r : ℤ) - (s : ℤ)).prod

/-- The coefficient `κ_r`. -/
def kappa (N r : ℕ) : ℚ :=
  (-1) ^ N * ((lagNum N r : ℚ) / (lagDen N r : ℚ)) * ((N + r + 1).factorial : ℚ) /
    ((r.factorial * N.factorial : ℕ) : ℚ)

/-- The Shapley weight `k! (n - k - 1)! / n!`. -/
def wt (n k : ℕ) : ℚ := ((k.factorial * (n - k - 1).factorial : ℕ) : ℚ) / (n.factorial : ℚ)

theorem lagNodes_toFinset (N r : ℕ) : (lagNodes N r).toFinset = (range (N + 1)).erase r := by
  ext s
  simp [lagNodes, and_comm]

theorem lagNodes_nodup (N r : ℕ) : (lagNodes N r).Nodup :=
  (List.nodup_range).filter _

theorem prod_lagNodes {M : Type*} [CommMonoid M] (N r : ℕ) (f : ℕ → M) :
    ((lagNodes N r).map f).prod = ∏ s ∈ (range (N + 1)).erase r, f s := by
  rw [← lagNodes_toFinset, List.prod_toFinset _ (lagNodes_nodup N r)]

/-- The polynomial `k! (X + 1) ⋯ (X + N - k)`. -/
noncomputable def wpoly (N k : ℕ) : ℚ[X] :=
  C (k.factorial : ℚ) * ∏ i ∈ range (N - k), (X + C ((i : ℚ) + 1))

theorem degree_wpoly_lt (N k : ℕ) : (wpoly N k).degree < ((range (N + 1)).card : WithBot ℕ) := by
  rw [card_range]
  have h1 : (wpoly N k).natDegree ≤ N - k := by
    unfold wpoly
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    have : ∀ i ∈ range (N - k), (X + C ((i : ℚ) + 1)).natDegree = 1 :=
      fun i _ => natDegree_X_add_C _
    rw [sum_congr rfl this]
    simp
  refine (degree_le_natDegree).trans_lt ?_
  exact_mod_cast (h1.trans (Nat.sub_le N k)).trans_lt (Nat.lt_succ_self N)

theorem eval_wpoly_nat (N k r : ℕ) :
    (wpoly N k).eval (r : ℚ) =
      ((k.factorial * (r + (N - k)).factorial : ℕ) : ℚ) / (r.factorial : ℚ) := by
  unfold wpoly
  rw [eval_mul, eval_C, eval_prod]
  have h := Nat.factorial_mul_ascFactorial r (N - k)
  rw [Nat.ascFactorial_eq_prod_range] at h
  have hr : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [eq_div_iff hr]
  have : ∏ i ∈ range (N - k), eval (r : ℚ) (X + C ((i : ℚ) + 1)) =
      ((∏ i ∈ range (N - k), (r + 1 + i) : ℕ) : ℚ) := by
    push_cast
    refine prod_congr rfl fun i _ => ?_
    simp only [eval_add, eval_X, eval_C]
    ring
  rw [this, ← h]
  push_cast
  ring

theorem eval_wpoly_neg (N k : ℕ) (hk : k ≤ N) :
    (wpoly N k).eval (-((N : ℚ) + 1)) = (-1) ^ (N - k) * (N.factorial : ℚ) := by
  unfold wpoly
  rw [eval_mul, eval_C, eval_prod]
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le N k)
  rw [Nat.sub_sub_self hk, Nat.descFactorial_eq_prod_range] at h
  have : ∏ i ∈ range (N - k), eval (-((N : ℚ) + 1)) (X + C ((i : ℚ) + 1)) =
      (-1) ^ (N - k) * ((∏ i ∈ range (N - k), (N - i) : ℕ) : ℚ) := by
    have hc : ((-1 : ℚ)) ^ (N - k) = ∏ _i ∈ range (N - k), (-1 : ℚ) := by simp
    rw [Nat.cast_prod, hc, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hi' : i < N - k := mem_range.1 hi
    simp only [eval_add, eval_X, eval_C]
    rw [Nat.cast_sub (by omega)]
    ring
  rw [this, ← h]
  push_cast
  ring

theorem eval_basis_eq (N r : ℕ) (x : ℚ) :
    (Lagrange.basis (range (N + 1)) (fun i : ℕ => (i : ℚ)) r).eval x =
      (∏ s ∈ (range (N + 1)).erase r, (x - s)) / ∏ s ∈ (range (N + 1)).erase r, ((r : ℚ) - s) := by
  rw [Lagrange.basis, eval_prod, ← prod_div_distrib]
  refine prod_congr rfl fun s _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  rw [inv_mul_eq_div]

theorem sum_kappa_mul_wt (N k : ℕ) (hk : k ≤ N) :
    ∑ r ∈ range (N + 1), kappa N r * wt (N + r + 1) k = (-1) ^ k := by
  have hinj : Set.InjOn (fun i : ℕ => (i : ℚ)) (range (N + 1)) :=
    fun a _ b _ h => by simpa using h
  have hF := Lagrange.eq_interpolate hinj (degree_wpoly_lt N k)
  have hev := congrArg (eval (-((N : ℚ) + 1))) hF
  rw [eval_wpoly_neg N k hk, Lagrange.interpolate_apply, eval_finsetSum] at hev
  simp only [eval_mul, eval_C] at hev
  have hN : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have key : ∀ r ∈ range (N + 1), kappa N r * wt (N + r + 1) k =
      (-1) ^ N / (N.factorial : ℚ) *
        ((wpoly N k).eval (r : ℚ) *
          (Lagrange.basis (range (N + 1)) (fun i : ℕ => (i : ℚ)) r).eval (-((N : ℚ) + 1))) := by
    intro r _
    rw [eval_basis_eq, eval_wpoly_nat, kappa, wt, lagNum, lagDen, prod_lagNodes, prod_lagNodes]
    push_cast
    have h1 : N + r + 1 - k - 1 = r + (N - k) := by omega
    rw [h1]
    have hr : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    have hNr : ((N + r + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  rw [sum_congr rfl key, ← mul_sum, ← hev]
  field_simp
  rw [← pow_add]
  have : N + (N - k) = k + 2 * (N - k) := by omega
  rw [this, pow_add, pow_mul]
  norm_num

end Problem
