import Proof.QntMath

/-!
# The average reduction: the Shapley values as a Hilbert-type system
-/

namespace Proof

open Problem

/-- The configuration of the average reduction with `s` padding answers. -/
def cfgA (A : List (List Bool)) (s : ℕ) : Cfg where
  K := (edgesF A).card + 1
  Z := 1
  oP := 0
  oN := s
  vpos := false

/-- The statistic of a coalition: `(m + 1) · (covered vertices) + |C|`. -/
def tau (m : ℕ) (C : Finset (ℕ × ℕ)) : ℕ := (m + 1) * ucov C + C.card

theorem avg_bag (z h : ℕ) :
    avg (Multiset.replicate z 0 + Multiset.replicate h (4 : ℚ)) =
      if h = 0 then 0 else 4 * (h : ℚ) / ((z : ℚ) + h) := by
  unfold avg
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add,
    Multiset.sum_replicate, smul_zero, zero_add, nsmul_eq_mul]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · subst h2; simp
  · push_cast; field_simp

theorem delta_avg (A : List (List Bool)) (s : ℕ) {C : Finset (ℕ × ℕ)} (hC : C ⊆ edgesF A) :
    aggQuery .avg (coal C true ∪ (exoL (cfgA A s) A).toFinset) -
      aggQuery .avg (coal C false ∪ (exoL (cfgA A s) A).toFinset) =
      4 / ((s : ℚ) + 1 + tau (edgesF A).card C) := by
  simp only [aggQuery]
  rw [bag_tauReLU _ A hC true rfl rfl, bag_tauReLU _ A hC false rfl rfl, avg_bag, avg_bag]
  simp only [cfgA, tau, ↓reduceIte, Bool.false_eq_true, one_ne_zero, sub_zero]
  push_cast; ring

/-- The weight of the coalitions with statistic `t`. -/
def W (A : List (List Bool)) (t : ℕ) : ℚ :=
  ∑ C ∈ (edgesF A).powerset.filter (fun C => tau (edgesF A).card C = t),
    wt (edgesF A).card C.card

/-- The size of the system minus one. -/
def T (A : List (List Bool)) : ℕ := ((edgesF A).card + 1) * (2 * A.length) + (edgesF A).card

/-- The index of the perfect matchings. -/
def tstar (A : List (List Bool)) : ℕ := ((edgesF A).card + 1) * (2 * A.length) + A.length

theorem tau_le {A : List (List Bool)} {C : Finset (ℕ × ℕ)} (hC : C ⊆ edgesF A) :
    tau (edgesF A).card C ≤ T A := by
  unfold tau T
  have h1 : ucov C ≤ 2 * A.length := by
    unfold ucov; have := card_fst_le_n hC; have := card_snd_le_n hC; omega
  have h2 : C.card ≤ (edgesF A).card := Finset.card_le_card hC
  have := Nat.mul_le_mul_left ((edgesF A).card + 1) h1
  omega

/-- **The Shapley values of the average reduction.** -/
theorem shapley_avg (A : List (List Bool)) (s : ℕ) :
    shapley .avg (inst (cfgA A s) A).endo (inst (cfgA A s) A).exo (inst (cfgA A s) A).fact =
      ∑ t ∈ Finset.range (T A + 1), 4 / ((s : ℚ) + 1 + t) * W A t := by
  rw [shapley_eq]
  rw [Finset.sum_congr rfl (fun C hC => by
    rw [delta_avg A s (Finset.mem_powerset.1 hC)])]
  rw [← Finset.sum_fiberwise_of_maps_to (g := tau (edgesF A).card) (t := Finset.range (T A + 1))
    (fun C hC => Finset.mem_range.2 (Nat.lt_succ_of_le (tau_le (Finset.mem_powerset.1 hC))))]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold W
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  simp only [Finset.mem_filter] at hC
  rw [hC.2]; ring

theorem W_tstar (A : List (List Bool)) :
    W A (tstar A) = wt (edgesF A).card A.length * Cslib.Complexity.ZeroOnePermanent A := by
  rw [zeroOnePermanent_eq_card]
  unfold W
  have hfilt : (edgesF A).powerset.filter (fun C => tau (edgesF A).card C = tstar A) =
      (edgesF A).powerset.filter (fun C => ucov C = C.card + A.length) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset]
    unfold tau tstar
    constructor
    · rintro ⟨hC, h⟩
      refine ⟨hC, ?_⟩
      have hu := ucov_le hC
      have hk : C.card ≤ (edgesF A).card := Finset.card_le_card hC
      have h1 : ucov C ≤ 2 * A.length := by
        unfold ucov; have := card_fst_le_n hC; have := card_snd_le_n hC; omega
      -- `(m+1) u + k = (m+1) 2n + n` with `k ≤ m` forces `u = 2n`, `k = n`
      rcases Nat.lt_or_ge (ucov C) (2 * A.length) with hlt | hge
      · exfalso
        have : ((edgesF A).card + 1) * ucov C + ((edgesF A).card + 1) ≤
            ((edgesF A).card + 1) * (2 * A.length) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
      · have : ucov C = 2 * A.length := le_antisymm h1 hge
        rw [this] at h ⊢
        omega
    · rintro ⟨hC, h⟩
      refine ⟨hC, ?_⟩
      obtain ⟨h1, h2, h3⟩ := eq_of_ucov_eq hC h
      rw [h, h3]; ring
  rw [hfilt, Finset.sum_congr rfl (fun C hC => by
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC
    rw [(eq_of_ucov_eq hC.1 hC.2).2.2]), Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Uniqueness for the Hilbert-type system.** -/
theorem hilbert_unique (N : ℕ) (x : ℕ → ℚ)
    (h : ∀ s < N, ∑ t ∈ Finset.range N, x t / ((s : ℚ) + 1 + t) = 0) :
    ∀ t < N, x t = 0 := by
  classical
  open Polynomial in
  let P : ℚ[X] := ∑ t ∈ Finset.range N,
    C (x t) * ∏ t' ∈ (Finset.range N).erase t, (X + C ((1 : ℚ) + t'))
  have hdeg : P.natDegree < N ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · exact Or.inr h0
    · left
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := N - 1) ?_) ?_
      · intro t ht
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        refine (Finset.sum_le_sum (fun t' _ => (Polynomial.natDegree_X_add_C _).le)).trans ?_
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        rw [Finset.card_erase_of_mem ht]; simp
      · omega
  have hroots : ∀ s < N, P.eval (s : ℚ) = 0 := by
    intro s hs
    have hprod : ∀ t ∈ Finset.range N,
        (∏ t' ∈ (Finset.range N).erase t, ((s : ℚ) + (1 + t'))) =
          (∏ t' ∈ Finset.range N, ((s : ℚ) + (1 + t'))) / ((s : ℚ) + 1 + t) := by
      intro t ht
      rw [← Finset.mul_prod_erase _ _ ht]
      have : (s : ℚ) + 1 + t ≠ 0 := by positivity
      field_simp
      ring
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    rw [Finset.sum_congr rfl (fun t ht => by rw [hprod t ht])]
    have := h s hs
    calc ∑ t ∈ Finset.range N, x t * ((∏ t' ∈ Finset.range N, ((s : ℚ) + (1 + t'))) /
          ((s : ℚ) + 1 + t))
        = (∏ t' ∈ Finset.range N, ((s : ℚ) + (1 + t'))) *
            ∑ t ∈ Finset.range N, x t / ((s : ℚ) + 1 + t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have hP : P = 0 := by
    rcases hdeg with hdeg | h0
    · apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
        (Finset.range N |>.image (fun s : ℕ => (s : ℚ)))
      · intro y hy
        simp only [Finset.mem_image, Finset.mem_range] at hy
        obtain ⟨s, hs, rfl⟩ := hy
        exact hroots s hs
      · rw [Finset.card_image_of_injective _ Nat.cast_injective]; simpa using hdeg
    · simp [P, h0]
  intro t ht
  have hev := congrArg (Polynomial.eval (-(1 : ℚ) - t)) hP
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_zero] at hev
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 ht)] at hev
  rw [Finset.sum_eq_zero (fun t' ht' => by
    have hne : t' ≠ t := Finset.ne_of_mem_erase ht'
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_range.2 ht⟩)
      (by push_cast; ring), mul_zero])] at hev
  rw [add_zero] at hev
  have hne : (∏ t' ∈ (Finset.range N).erase t, (-(1 : ℚ) - t + (1 + t'))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro t' ht'
    have : (t' : ℚ) ≠ t := by exact_mod_cast Finset.ne_of_mem_erase ht'
    intro h'; apply this; linarith
  exact (mul_eq_zero.1 hev).resolve_right hne

end Proof
