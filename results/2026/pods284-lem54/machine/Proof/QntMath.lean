import Proof.Bag

/-!
# The quantile reduction: closed form of the Shapley value
-/

namespace Proof

open Problem

/-- `step g = 1` if `g > 0`, `1/2` if `g = 0`, `0` if `g < 0`. -/
def step (g : ℚ) : ℚ := ((if 0 < g then 1 else 0) + (if 0 ≤ g then 1 else 0)) / 2

theorem getD_bin (z o j : ℕ) :
    (List.replicate z (0 : ℚ) ++ List.replicate o 1).getD j 0 = if j < z + o ∧ z ≤ j then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases hj : j < z
  · simp [hj]; try omega
  · simp only [List.length_replicate, hj, ↓reduceIte, List.getElem?_replicate]
    by_cases hj' : j - z < o
    · simp [hj']; try omega
    · simp [hj']; try omega

/-- **The quantile of a bag of zeros and ones.** -/
theorem qnt_bin {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (z o : ℕ) (hN : 0 < z + o) :
    qnt q (Multiset.replicate z 0 + Multiset.replicate o 1) =
      ((if (z : ℚ) < q * (z + o) then 1 else 0) + (if (z : ℚ) ≤ q * (z + o) then 1 else 0)) / 2 := by
  have hcard : (Multiset.replicate z (0 : ℚ) + Multiset.replicate o 1).card = z + o := by simp
  have hsort : (Multiset.replicate z (0 : ℚ) + Multiset.replicate o 1).sort (· ≤ ·) =
      List.replicate z 0 ++ List.replicate o 1 := by
    rw [show Multiset.replicate z (0 : ℚ) + Multiset.replicate o 1 =
      ((List.replicate z 0 ++ List.replicate o 1 : List ℚ) : Multiset ℚ) by
        rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate],
      Multiset.coe_sort]
    apply List.mergeSort_eq_self
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_replicate.2 (Or.inr le_rfl)
    · exact List.pairwise_replicate.2 (Or.inr le_rfl)
    · intro a ha b hb
      rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]; norm_num
  unfold qnt
  simp only [hcard, hsort]
  rw [if_neg (by omega)]
  simp only [getD_bin]
  set N : ℕ := z + o with hNdef
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hqN0 : 0 < q * N := mul_pos hq0 hNq
  have hqN1 : q * N < N := by nlinarith
  push_cast
  -- the first index
  have hc1 : 1 ≤ ⌈q * N⌉ := Int.one_le_ceil_iff.mpr hqN0
  have hcN : ⌈q * N⌉ ≤ N := Int.ceil_le.mpr (by exact_mod_cast hqN1.le)
  have hf0 : 0 ≤ ⌊q * N⌋ := Int.floor_nonneg.mpr hqN0.le
  have hfN : ⌊q * N⌋ < N := by
    have := Int.floor_le (q * N)
    have : (⌊q * N⌋ : ℚ) < N := by linarith
    exact_mod_cast this
  have e1 : (⌈q * N⌉.toNat - 1 < N ∧ z ≤ ⌈q * N⌉.toNat - 1) ↔ (z : ℚ) < q * N := by
    constructor
    · rintro ⟨_, h⟩
      have : (z : ℤ) + 1 ≤ ⌈q * N⌉ := by omega
      by_contra hc
      push Not at hc
      have : ⌈q * N⌉ ≤ (z : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hc)
      omega
    · intro h
      refine ⟨by omega, ?_⟩
      have : (z : ℤ) < ⌈q * N⌉ := by
        have := Int.le_ceil (q * N)
        by_contra hc; push Not at hc
        have : (⌈q * N⌉ : ℚ) ≤ z := by exact_mod_cast hc
        linarith
      omega
  have e2 : ((⌊q * N + 1⌋).toNat - 1 < N ∧ z ≤ (⌊q * N + 1⌋).toNat - 1) ↔ (z : ℚ) ≤ q * N := by
    rw [Int.floor_add_one]
    constructor
    · rintro ⟨_, h⟩
      have hz : (z : ℤ) ≤ ⌊q * N⌋ := by omega
      have := Int.floor_le (q * N)
      have : (z : ℚ) ≤ (⌊q * N⌋ : ℚ) := by exact_mod_cast hz
      linarith
    · intro h
      have : (z : ℤ) ≤ ⌊q * N⌋ := Int.le_floor.mpr (by exact_mod_cast h)
      omega
  have hN' : (z : ℚ) + o = (N : ℚ) := by simp [hNdef]
  rw [hN']
  simp only [e1, e2]

theorem step_eq_qnt {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (z o : ℕ) (hN : 0 < z + o) :
    qnt q (Multiset.replicate z 0 + Multiset.replicate o 1) =
      step ((q.num : ℚ) * o - ((q.den : ℚ) - q.num) * z) := by
  rw [qnt_bin hq0 hq1 z o hN, step]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hq : q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
  have key : (q.num : ℚ) * o - ((q.den : ℚ) - q.num) * z = q.den * (q * (z + o) - z) := by
    rw [show (q.den : ℚ) * (q * (z + o) - z) = (q * q.den) * (z + o) - q.den * z by ring,
      Rat.mul_den_eq_num]; ring
  rw [key]
  congr 2
  · congr 1; apply propext; constructor
    · intro h; exact mul_pos hd (by linarith)
    · intro h; by_contra hc; push Not at hc; nlinarith
  · congr 1; apply propext; constructor
    · intro h; exact mul_nonneg hd.le (by linarith)
    · intro h; by_contra hc; push Not at hc; nlinarith

/-- The configuration of the quantile reduction, for `q = a / b`. -/
def cfgQ (q : ℚ) (n : ℕ) : Cfg where
  K := 2 * (q.den - q.num.toNat)
  Z := 2 * q.num.toNat
  oP := q.den - q.num.toNat
  oN := 2 * q.num.toNat * n + q.num.toNat
  vpos := true

theorem delta_qnt {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (A : List (List Bool)) {C : Finset (ℕ × ℕ)}
    (hC : C ⊆ edgesF A) :
    aggQuery (.qnt ⟨q, hq0, hq1⟩) (coal C true ∪ (exoL (cfgQ q A.length) A).toFinset) -
      aggQuery (.qnt ⟨q, hq0, hq1⟩) (coal C false ∪ (exoL (cfgQ q A.length) A).toFinset) =
      if ucov C = C.card + A.length then 1 / 2 else 0 := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq0
  have hlt : q.num < q.den := by
    rw [← Rat.num_div_den q] at hq1
    have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    rw [div_lt_one hd] at hq1; exact_mod_cast hq1
  have hab : q.num.toNat < q.den := by omega
  have ha1 : 1 ≤ q.num.toNat := by omega
  have hnumq : (q.num : ℚ) = ((q.num.toNat : ℕ) : ℚ) := by
    have := Int.toNat_of_nonneg hnum.le; exact_mod_cast this.symm
  simp only [aggQuery]
  rw [bag_tauPos _ A hC true, bag_tauPos _ A hC false]
  simp only [cfgQ, ↓reduceIte, add_zero, Bool.false_eq_true]
  rw [step_eq_qnt hq0 hq1 _ _ (by omega), step_eq_qnt hq0 hq1 _ _ (by omega), hnumq]
  have hu := ucov_le hC
  generalize q.num.toNat = a at *
  generalize q.den = b at *
  generalize ucov C = u at *
  generalize C.card = k at *
  generalize A.length = n at *
  push_cast [Nat.cast_sub hab.le]
  have hbq : (1 : ℚ) ≤ (b : ℚ) - a := by
    have : ((a + 1 : ℕ) : ℚ) ≤ b := by exact_mod_cast hab
    push_cast at this; linarith
  have ha1q : (1 : ℚ) ≤ a := by exact_mod_cast ha1
  split_ifs with h
  · have hu' : (u : ℚ) = k + n := by exact_mod_cast h
    unfold step
    rw [hu']
    have e1 : (a : ℚ) * ((b - a) + 1 + 2 * (b - a) * (k + n)) -
        (b - a) * (2 * a * n + a + 2 * a * k) = a := by ring
    have e2 : (a : ℚ) * ((b - a) + 2 * (b - a) * (k + n)) -
        (b - a) * (2 * a * n + a + 2 * a * k) = 0 := by ring
    rw [e1, e2]
    have : (0 : ℚ) < a := by linarith
    simp [this]; norm_num
  · have hu' : (u : ℚ) + 1 ≤ k + n := by
      have : u + 1 ≤ k + n := by omega
      exact_mod_cast this
    unfold step
    have hp : (2 : ℚ) * a ≤ 2 * a * (b - a) := by nlinarith
    have hm : 2 * a * (b - a) * ((u : ℚ) - (k + n)) ≤ -(2 * a * (b - a)) := by
      have h1 : (u : ℚ) - (k + n) ≤ -1 := by linarith
      have h2 : (0 : ℚ) ≤ 2 * a * (b - a) := by linarith
      nlinarith
    have e1 : (a : ℚ) * ((b - a) + 1 + 2 * (b - a) * u) -
        (b - a) * (2 * a * n + a + 2 * a * k) < 0 := by
      have : (a : ℚ) * ((b - a) + 1 + 2 * (b - a) * u) -
        (b - a) * (2 * a * n + a + 2 * a * k) = a + 2 * a * (b - a) * ((u : ℚ) - (k + n)) := by
        ring
      rw [this]; linarith
    have e2 : (a : ℚ) * ((b - a) + 2 * (b - a) * u) -
        (b - a) * (2 * a * n + a + 2 * a * k) < 0 := by
      have : (a : ℚ) * ((b - a) + 2 * (b - a) * u) -
        (b - a) * (2 * a * n + a + 2 * a * k) = 2 * a * (b - a) * ((u : ℚ) - (k + n)) := by
        ring
      rw [this]; linarith
    simp [not_lt.mpr e1.le, not_lt.mpr e2.le, not_le.mpr e1, not_le.mpr e2]

/-- **Closed form of the Shapley value in the quantile reduction.** -/
theorem shapley_qnt {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (A : List (List Bool)) :
    shapley (.qnt ⟨q, hq0, hq1⟩) (inst (cfgQ q A.length) A).endo (inst (cfgQ q A.length) A).exo
        (inst (cfgQ q A.length) A).fact =
      wt (edgesF A).card A.length / 2 * Cslib.Complexity.ZeroOnePermanent A := by
  rw [shapley_eq, zeroOnePermanent_eq_card]
  rw [Finset.sum_congr rfl (fun C hC => by
    rw [delta_qnt hq0 hq1 A (Finset.mem_powerset.1 hC)])]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun C hC => by
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC
    rw [(eq_of_ucov_eq hC.1 hC.2).2.2]), Finset.sum_const, nsmul_eq_mul]
  ring

end Proof
