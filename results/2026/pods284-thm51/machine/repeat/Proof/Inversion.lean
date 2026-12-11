import Mathlib

/-!
# Inversion formulas

* `lagrange_nodes`: Lagrange extrapolation from the nodes `0, …, K`.
* `recoverD_Pd`: recovering `x₀, …, x_K` from the values `P(e) = Σ_k x_k k! (K+e-k)!/e!`,
  `e = 0, …, K` (the Shapley values with `e` blocking players, scaled).
* `recoverP_spec`: recovering `g_M` from the values `Σ_c g_c / (c + 1 + p)`, `p = 0, …, M`.
-/

open Finset Polynomial

namespace Problem

theorem prod_range_nat_sub (e : ℕ) : ∏ e' ∈ range e, ((e : ℚ) - e') = e.factorial := by
  rw [← prod_range_reflect]
  have : ∀ i ∈ range e, ((e : ℚ) - ((e - 1 - i : ℕ) : ℚ)) = ((i + 1 : ℕ) : ℚ) := by
    intro i hi
    rw [mem_range] at hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [prod_congr rfl this, ← Nat.cast_prod, prod_range_add_one_eq_factorial]

theorem prod_erase_nodes (K e : ℕ) (he : e ≤ K) :
    ∏ e' ∈ (range (K + 1)).erase e, ((e : ℚ) - e') =
      (-1) ^ (K - e) * (e.factorial * (K - e).factorial) := by
  have hsplit : (range (K + 1)).erase e = range e ∪ Ico (e + 1) (K + 1) := by
    ext t; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  rw [hsplit, prod_union (by
    rw [disjoint_left]; intro t h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega)]
  rw [prod_range_nat_sub, prod_Ico_eq_prod_range]
  have : ∀ i ∈ range (K + 1 - (e + 1)), ((e : ℚ) - ((e + 1 + i : ℕ) : ℚ)) = -((i + 1 : ℕ) : ℚ) := by
    intro i _; push_cast; ring
  rw [prod_congr rfl this, prod_neg, ← Nat.cast_prod, prod_range_add_one_eq_factorial,
    show K + 1 - (e + 1) = K - e by omega, card_range]
  ring

/-- **Lagrange extrapolation** from the nodes `0, …, K`. -/
theorem lagrange_nodes (K : ℕ) (f : ℚ[X]) (hf : f.natDegree ≤ K) (z : ℚ) :
    f.eval z * K.factorial = ∑ e ∈ range (K + 1),
      f.eval (e : ℚ) * ((-1) ^ (K - e) * K.choose e) * ∏ e' ∈ (range (K + 1)).erase e, (z - e') := by
  have hinj : Set.InjOn (fun e : ℕ => (e : ℚ)) (range (K + 1) : Set ℕ) :=
    fun a _ b _ h => by simpa using h
  have hdeg : f.degree < #(range (K + 1)) := by
    rw [card_range]
    calc f.degree ≤ f.natDegree := degree_le_natDegree
      _ < (K + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hf
  have hf' := Lagrange.eq_interpolate hinj hdeg
  conv_lhs => rw [hf']
  rw [Lagrange.interpolate_apply, eval_finsetSum, sum_mul]
  apply sum_congr rfl
  intro e he
  rw [mem_range] at he
  rw [eval_mul, eval_C]
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [eval_prod]
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  rw [prod_mul_distrib, prod_inv_distrib, prod_erase_nodes K e (by omega)]
  have hK : (K.factorial : ℚ) = K.choose e * (e.factorial * (K - e).factorial) := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show e ≤ K by omega)]; push_cast; ring
  rw [hK]
  have h1 : ((e.factorial : ℚ) * (K - e).factorial) ≠ 0 := by positivity
  have h2 : ((-1 : ℚ) ^ (K - e)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  field_simp
  rw [h2]; ring

/-! ### Alternating binomial identity -/

theorem sum_alt_choose_mul_choose (N m : ℕ) :
    ∑ j ∈ range (N + 1), (-1 : ℚ) ^ j * N.choose j * j.choose m =
      if N = m then (-1) ^ m else 0 := by
  by_cases hmN : m ≤ N
  · have hsplit : range (N + 1) = range m ∪ Ico m (N + 1) := by
      ext t; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [hsplit, sum_union (by
      rw [disjoint_left]; intro t h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega)]
    rw [sum_eq_zero (fun j hj => by
      rw [mem_range] at hj; rw [Nat.choose_eq_zero_of_lt hj]; simp)]
    rw [zero_add, sum_Ico_eq_sum_range, show N + 1 - m = (N - m) + 1 by omega]
    have : ∀ l ∈ range (N - m + 1), (-1 : ℚ) ^ (m + l) * N.choose (m + l) * (m + l).choose m =
        (-1) ^ m * N.choose m * ((-1) ^ l * (N - m).choose l) := by
      intro l hl
      rw [mem_range] at hl
      have := Nat.choose_mul (n := N) (k := m + l) (s := m) (by omega)
      rw [show m + l - m = l by omega] at this
      rw [pow_add]
      have h' : (N.choose (m + l) : ℚ) * (m + l).choose m = N.choose m * (N - m).choose l := by
        exact_mod_cast this
      rw [mul_assoc, h']; ring
    rw [sum_congr rfl this, ← mul_sum]
    have h3 := Int.alternating_sum_range_choose (n := N - m)
    have h4 : ∑ l ∈ range (N - m + 1), ((-1 : ℚ) ^ l * ((N - m).choose l : ℚ)) =
        if N - m = 0 then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : ℚ)) h3
      push_cast at this
      rw [this]
    rw [h4]
    by_cases h : N = m
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]; simp
  · rw [if_neg (by omega)]
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (show j < m by omega)]
    simp

/-! ### Recovering the coefficients from scaled Shapley values -/

/-- The scaled value `P(e) = Σ_k x_k k! (K + e - k)! / e!`. -/
noncomputable def Pd (K : ℕ) (x : ℕ → ℚ) (e : ℕ) : ℚ :=
  ∑ k ∈ range (K + 1), x k * k.factorial * (((K + e - k).factorial : ℚ) / e.factorial)

/-- `T_j = K! P(-j-1)`, extrapolated from `P(0), …, P(K)`. -/
noncomputable def Tj (K : ℕ) (P : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ e ∈ range (K + 1), P e * ((-1) ^ (K - e) * K.choose e) *
    ∏ e' ∈ (range (K + 1)).erase e, (-(j : ℚ) - 1 - e')

/-- The recovered coefficient `x_k`. -/
noncomputable def recoverD (K : ℕ) (P : ℕ → ℚ) (k : ℕ) : ℚ :=
  K.choose k / (K.factorial : ℚ) ^ 2 *
    ∑ j ∈ range (K - k + 1), (-1) ^ j * (K - k).choose j * Tj K P j

/-- The polynomial `Σ_k x_k k! (X + 1) ⋯ (X + K - k)`. -/
noncomputable def Ppoly (K : ℕ) (x : ℕ → ℚ) : ℚ[X] :=
  ∑ k ∈ range (K + 1), C (x k * k.factorial) * ∏ i ∈ range (K - k), (X + C ((i : ℚ) + 1))

theorem natDegree_Ppoly (K : ℕ) (x : ℕ → ℚ) : (Ppoly K x).natDegree ≤ K := by
  unfold Ppoly
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [mem_range] at hk
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
  omega

theorem prod_range_add_eq (e m : ℕ) :
    ∏ i ∈ range m, ((e : ℚ) + (i + 1)) = ((e + m).factorial : ℚ) / e.factorial := by
  induction m with
  | zero => simp [Nat.factorial_ne_zero]
  | succ m ih =>
    rw [prod_range_succ, ih, show e + (m + 1) = (e + m) + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem eval_Ppoly_nat (K : ℕ) (x : ℕ → ℚ) (e : ℕ) : (Ppoly K x).eval (e : ℚ) = Pd K x e := by
  unfold Ppoly Pd
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [prod_range_add_eq, show e + (K - k) = K + e - k by omega]

theorem prod_range_sub_eq_desc (j m : ℕ) :
    ∏ i ∈ range m, ((-(j : ℚ) - 1) + (i + 1)) = (-1) ^ m * (j.descFactorial m : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ, pow_succ]
    by_cases h : m ≤ j
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_of_lt (by omega)]; simp

theorem eval_Ppoly_neg (K : ℕ) (x : ℕ → ℚ) (j : ℕ) :
    (Ppoly K x).eval (-(j : ℚ) - 1) =
      ∑ k ∈ range (K + 1), x k * k.factorial * ((-1) ^ (K - k) * (j.descFactorial (K - k) : ℚ)) := by
  unfold Ppoly
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [prod_range_sub_eq_desc]

theorem Tj_Pd (K : ℕ) (x : ℕ → ℚ) (j : ℕ) :
    Tj K (Pd K x) j = (Ppoly K x).eval (-(j : ℚ) - 1) * K.factorial := by
  rw [lagrange_nodes K _ (natDegree_Ppoly K x)]
  unfold Tj
  apply sum_congr rfl
  intro e _
  rw [eval_Ppoly_nat]

theorem recoverD_Pd (K : ℕ) (x : ℕ → ℚ) {k : ℕ} (hk : k ≤ K) : recoverD K (Pd K x) k = x k := by
  unfold recoverD
  simp_rw [Tj_Pd, eval_Ppoly_neg]
  -- exchange the sums
  have hinner : ∀ k' ∈ range (K + 1),
      ∑ j ∈ range (K - k + 1), (-1 : ℚ) ^ j * ((K - k).choose j : ℚ) *
        (x k' * k'.factorial * ((-1) ^ (K - k') * (j.descFactorial (K - k') : ℚ)) * K.factorial) =
      if k' = k then x k * k.factorial * (K - k).factorial * K.factorial else 0 := by
    intro k' hk'
    rw [mem_range] at hk'
    have : ∀ j ∈ range (K - k + 1), (-1 : ℚ) ^ j * ((K - k).choose j : ℚ) *
        (x k' * k'.factorial * ((-1) ^ (K - k') * (j.descFactorial (K - k') : ℚ)) * K.factorial) =
        (x k' * k'.factorial * (-1) ^ (K - k') * (K - k').factorial * K.factorial) *
          ((-1 : ℚ) ^ j * (K - k).choose j * j.choose (K - k')) := by
      intro j _
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    rw [sum_congr rfl this, ← mul_sum, sum_alt_choose_mul_choose]
    by_cases h : k' = k
    · subst h
      rw [if_pos rfl, if_pos rfl]
      have h2 : ((-1 : ℚ) ^ (K - k')) * (-1) ^ (K - k') = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      calc x k' * ↑k'.factorial * (-1) ^ (K - k') * ↑(K - k').factorial * ↑K.factorial * (-1) ^ (K - k')
          = x k' * ↑k'.factorial * ↑(K - k').factorial * ↑K.factorial *
              ((-1) ^ (K - k') * (-1) ^ (K - k')) := by ring
        _ = _ := by rw [h2, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  have hswap : ∑ j ∈ range (K - k + 1), (-1 : ℚ) ^ j * ((K - k).choose j : ℚ) *
      ((∑ k' ∈ range (K + 1), x k' * k'.factorial * ((-1) ^ (K - k') *
        (j.descFactorial (K - k') : ℚ))) * K.factorial) =
      ∑ k' ∈ range (K + 1), ∑ j ∈ range (K - k + 1), (-1 : ℚ) ^ j * ((K - k).choose j : ℚ) *
        (x k' * k'.factorial * ((-1) ^ (K - k') * (j.descFactorial (K - k') : ℚ)) * K.factorial) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_mul, mul_sum]
  rw [hswap, sum_congr rfl hinner, sum_ite_eq' (range (K + 1)) k, if_pos (by rw [mem_range]; omega)]
  have hK : (K.factorial : ℚ) = K.choose k * (k.factorial * (K - k).factorial) := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]; push_cast; ring
  have hne : (K.factorial : ℚ) ≠ 0 := by positivity
  have hc : (K.choose k : ℚ) * (k.factorial * (K - k).factorial) = K.factorial := hK.symm
  field_simp
  rw [← hc]; ring

/-! ### Recovering the last coefficient of a sum of simple fractions -/

/-- The recovered coefficient `g_M` from the values `N(p) = (Σ_c g_c/(c+1+p)) Π_c (c+1+p)`. -/
noncomputable def recoverP (M : ℕ) (N : ℕ → ℚ) : ℚ :=
  (∑ e ∈ range (M + 1), N e * ((-1) ^ (M - e) * M.choose e) *
      ∏ e' ∈ (range (M + 1)).erase e, (-(M : ℚ) - 1 - e')) /
    (M.factorial * ((-1) ^ M * M.factorial))

noncomputable def Npoly (M : ℕ) (g : ℕ → ℚ) : ℚ[X] :=
  ∑ c ∈ range (M + 1), C (g c) * ∏ c' ∈ (range (M + 1)).erase c, (X + C ((c' : ℚ) + 1))

theorem natDegree_Npoly (M : ℕ) (g : ℕ → ℚ) : (Npoly M g).natDegree ≤ M := by
  unfold Npoly
  apply natDegree_sum_le_of_forall_le
  intro c hc
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_X_add_C, sum_const, card_erase_of_mem hc, card_range, smul_eq_mul, mul_one]
  omega

theorem eval_Npoly_nat (M : ℕ) (g : ℕ → ℚ) (p : ℕ) :
    (Npoly M g).eval (p : ℚ) =
      (∑ c ∈ range (M + 1), g c / ((c : ℚ) + 1 + p)) * ∏ c ∈ range (M + 1), ((c : ℚ) + 1 + p) := by
  unfold Npoly
  rw [eval_finsetSum, sum_mul]
  apply sum_congr rfl
  intro c hc
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [← mul_prod_erase _ _ hc]
  have : ((c : ℚ) + 1 + p) ≠ 0 := by positivity
  field_simp
  congr 1
  apply prod_congr rfl
  intro c' _; ring

theorem eval_Npoly_neg (M : ℕ) (g : ℕ → ℚ) :
    (Npoly M g).eval (-(M : ℚ) - 1) = g M * ((-1) ^ M * M.factorial) := by
  unfold Npoly
  rw [eval_finsetSum, sum_eq_single M]
  · rw [eval_mul, eval_C, eval_prod]
    simp only [eval_add, eval_X, eval_C]
    congr 1
    rw [show (range (M + 1)).erase M = range M by
      ext t; simp only [mem_erase, mem_range]; omega]
    have : ∀ c ∈ range M, (-(M : ℚ) - 1 + ((c : ℚ) + 1)) = -((M : ℚ) - c) := by
      intro c _; ring
    rw [prod_congr rfl this, prod_neg, prod_range_nat_sub, card_range]
  · intro c hc hcM
    rw [eval_mul, eval_C, eval_prod]
    simp only [eval_add, eval_X, eval_C]
    rw [prod_eq_zero (i := M) (by
      rw [mem_erase, mem_range]; exact ⟨fun h => hcM h.symm, by omega⟩) (by ring)]
    ring
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem recoverP_spec (M : ℕ) (g : ℕ → ℚ) :
    recoverP M (fun p => (∑ c ∈ range (M + 1), g c / ((c : ℚ) + 1 + p)) *
      ∏ c ∈ range (M + 1), ((c : ℚ) + 1 + p)) = g M := by
  unfold recoverP
  have h := lagrange_nodes M (Npoly M g) (natDegree_Npoly M g) (-(M : ℚ) - 1)
  simp_rw [eval_Npoly_nat] at h
  rw [← h, eval_Npoly_neg]
  have h1 : (M.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((-1 : ℚ) ^ M) ≠ 0 := by simp
  field_simp

end Problem
