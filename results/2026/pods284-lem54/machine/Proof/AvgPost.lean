import Proof.QntMain
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination

/-!
# The average reduction: post-processing by solving the Hilbert-type system
-/

namespace Proof

open Problem Turing.MultiTapeTM Cslib.Complexity Cslib.LinearAlgebra Matrix

/-- The instance with `s` padding answers. -/
def IA (p : List (List Bool) × ℕ) : Instance := inst (cfgA p.1 p.2) p.1

/-- Number of queries. -/
def Lq (A : List (List Bool)) : ℕ := T A + 1

/-- Bit budget exponent. -/
def kA (A : List (List Bool)) : ℕ :=
  (edgesF A).card + Lq A + ((edgesF A).card + 1) * ((edgesF A).card + 1) + 2 * Lq A * Lq A + 3

/-- Bits read per query. -/
def Bq (A : List (List Bool)) : ℕ := 2 * kA A + 2

/-- The rows of the system matrix: entry `(s, t)` is `4 / (s + 1 + t)`. -/
def rowsH (L : ℕ) : List (List ℚ) :=
  (List.range L).map fun s : ℕ => (List.range L).map fun t : ℕ => 4 / ((s : ℚ) + 1 + (t : ℚ))

/-- The system for given right-hand sides. -/
def sysH (L : ℕ) (vals : List ℚ) : LinearSystemInput := ⟨⟨L, L, rowsH L⟩, vals⟩

/-- The solution of the system, as a list. -/
def solH (L : ℕ) (vals : List ℚ) : List ℚ := ((ratSolve (sysH L vals)).solution.getD [])

theorem solH_eq (L : ℕ) (w : ℕ → ℚ) (vals : List ℚ)
    (hv : ∀ s < L, vals.getD s 0 = ∑ t ∈ Finset.range L, 4 / ((s : ℚ) + 1 + t) * w t) :
    (solH L vals).length = L ∧ ∀ t < L, (solH L vals).getD t 0 = w t := by
  have spec := ratSolve_spec (sysH L vals)
  simp only at spec
  have hentry : ∀ (i j : ℕ), i < L → j < L →
      (sysH L vals).matrix.entry i j = 4 / ((i : ℚ) + 1 + j) := by
    intro i j hi hj
    simp only [sysH, RatTable.entry, rowsH, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]
  have hmul : ∀ (y : ℕ → ℚ) (i : Fin (sysH L vals).matrix.numRows),
      ((sysH L vals).matrix.toMatrix *ᵥ fun j => y j.val) i =
        ∑ t ∈ Finset.range L, 4 / ((i.val : ℚ) + 1 + t) * y t := by
    intro y i
    simp only [Matrix.mulVec, dotProduct, RatTable.toMatrix_apply]
    have hL : (sysH L vals).matrix.numCols = L := rfl
    have hi : i.val < L := i.isLt
    rw [← Fin.sum_univ_eq_sum_range (fun t => 4 / ((i.val : ℚ) + 1 + t) * y t) L]
    refine Fintype.sum_equiv (finCongr hL) _ _ fun j => ?_
    rw [hentry i.val j.val hi (by simpa [hL] using j.isLt)]
    rfl
  have hex : ∃ x : Fin (sysH L vals).matrix.numCols → ℚ,
      (sysH L vals).matrix.toMatrix *ᵥ x = fun i => (sysH L vals).rhs.getD i.val 0 := by
    refine ⟨fun j => w j.val, funext fun i => ?_⟩
    rw [hmul w i]
    exact (hv i.val i.isLt).symm
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (fun h => (spec.2.mp h) hex)
  obtain ⟨hlen, hsol⟩ := spec.1 x hx
  have hsolH : solH L vals = x := by simp [solH, hx]
  rw [hsolH]
  refine ⟨hlen, ?_⟩
  have hzero := hilbert_unique L (fun t => 4 * (x.getD t 0 - w t)) (fun s hs => by
    have h1 := congrFun hsol ⟨s, hs⟩
    rw [hmul (fun t => x.getD t 0) ⟨s, hs⟩] at h1
    have h2 := hv s hs
    simp only [sysH] at h1
    rw [← h1] at h2
    have : ∑ t ∈ Finset.range L, 4 * (x.getD t 0 - w t) / ((s : ℚ) + 1 + t) =
        ∑ t ∈ Finset.range L, 4 / ((s : ℚ) + 1 + t) * x.getD t 0 -
          ∑ t ∈ Finset.range L, 4 / ((s : ℚ) + 1 + t) * w t := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [this, h2, sub_self])
  intro t ht
  have := hzero t ht
  linarith

theorem chunk_ofFn (F : ℕ → ℕ → Bool) (L B s : ℕ) (hs : s < L) :
    ((List.ofFn fun j : Fin (L * B) => F (j / B) (j % B)).drop (s * B)).take B =
      List.ofFn fun i : Fin B => F s i := by
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB; simp
  have hle : s * B + B ≤ L * B := by
    calc s * B + B = (s + 1) * B := by ring
      _ ≤ L * B := Nat.mul_le_mul_right _ hs
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · simp; omega
  · simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    · rw [show s * B + i = i + B * s by ring, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (by simpa using h₂)]; simp
    · rw [show s * B + i = i + B * s by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by simpa using h₂)]

/-- The numerators of the weights `W A t`. -/
def Inum (A : List (List Bool)) (t : ℕ) : ℕ :=
  ∑ C ∈ (edgesF A).powerset.filter (fun C => tau (edgesF A).card C = t),
    C.card.factorial * ((edgesF A).card - C.card).factorial

theorem W_eq (A : List (List Bool)) (t : ℕ) :
    W A t = (Inum A t : ℚ) / (((edgesF A).card + 1).factorial : ℕ) := by
  unfold W Inum wt
  rw [Nat.cast_sum, Finset.sum_div]

theorem Inum_le (A : List (List Bool)) (t : ℕ) :
    Inum A t ≤ 2 ^ (edgesF A).card * ((edgesF A).card + 1).factorial := by
  unfold Inum
  calc _ ≤ ∑ C ∈ (edgesF A).powerset.filter (fun C => tau (edgesF A).card C = t),
        ((edgesF A).card + 1).factorial := Finset.sum_le_sum fun C hC => by
          have hk : C.card ≤ (edgesF A).card :=
            Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1)
          have h3 := Nat.le_of_dvd (Nat.factorial_pos _)
            (Nat.factorial_mul_factorial_dvd_factorial hk)
          exact h3.trans (Nat.factorial_le (Nat.le_succ _))
    _ ≤ ∑ C ∈ (edgesF A).powerset, ((edgesF A).card + 1).factorial :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by simp

theorem sum_rep (L s M : ℕ) (I : ℕ → ℕ) (hM : 0 < M) :
    ∑ t ∈ Finset.range L, 4 / ((s : ℚ) + 1 + t) * ((I t : ℚ) / M) =
      ((∑ t ∈ Finset.range L, 4 * I t * ∏ t' ∈ (Finset.range L).erase t, (s + 1 + t') : ℕ) : ℚ) /
        ((M * ∏ t ∈ Finset.range L, (s + 1 + t) : ℕ) : ℚ) := by
  have hD : ((M * ∏ t ∈ Finset.range L, (s + 1 + t) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hD, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.mul_prod_erase _ _ ht]
  have h1 : ((s : ℚ) + 1 + t) ≠ 0 := by positivity
  have h2 : (M : ℚ) ≠ 0 := by positivity
  field_simp

theorem Nsum_le (L s B : ℕ) (I : ℕ → ℕ) (hI : ∀ t, I t ≤ B) :
    ∑ t ∈ Finset.range L, 4 * I t * ∏ t' ∈ (Finset.range L).erase t, (s + 1 + t') ≤
      L * (4 * B * ∏ t ∈ Finset.range L, (s + 1 + t)) := by
  calc _ ≤ ∑ t ∈ Finset.range L, 4 * B * ∏ t ∈ Finset.range L, (s + 1 + t) :=
        Finset.sum_le_sum fun t ht => by
          refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (hI t)) ?_
          rw [← Finset.mul_prod_erase _ _ ht]
          exact Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := by simp

theorem prod_le (L s : ℕ) (hs : s < L) :
    ∏ t ∈ Finset.range L, (s + 1 + t) ≤ 2 ^ (2 * L * L) := by
  calc ∏ t ∈ Finset.range L, (s + 1 + t) ≤ ∏ t ∈ Finset.range L, 2 ^ (2 * L) :=
        Finset.prod_le_prod' fun t ht => by
          have := Finset.mem_range.1 ht
          have h4 : s + 1 + t ≤ 2 * L := by omega
          exact h4.trans (Nat.lt_two_pow_self).le
    _ = 2 ^ (2 * L * L) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]

/-- **Size of the counted number in the average reduction.** -/
theorem count_IA_lt (A : List (List Bool)) (s : ℕ) (hs : s < Lq A) :
    count .avg (IA (A, s)) < 2 ^ Bq A := by
  unfold IA
  simp only
  rw [count_inst, shapley_avg]
  have hL : T A + 1 = Lq A := rfl
  rw [hL]
  simp only [W_eq]
  rw [sum_rep _ _ _ _ (Nat.factorial_pos _)]
  have hI := Nsum_le (Lq A) s _ (Inum A) (Inum_le A)
  have hP := prod_le (Lq A) s hs
  have hF := factorial_le_two_pow ((edgesF A).card + 1)
  have hPpos : 0 < ∏ t ∈ Finset.range (Lq A), (s + 1 + t) :=
    Finset.prod_pos fun t _ => by omega
  generalize (∑ t ∈ Finset.range (Lq A), 4 * Inum A t *
    ∏ t' ∈ (Finset.range (Lq A)).erase t, (s + 1 + t')) = N at hI ⊢
  generalize ∏ t ∈ Finset.range (Lq A), (s + 1 + t) = P at hI hP hPpos ⊢
  have hMpos : 0 < ((edgesF A).card + 1).factorial := Nat.factorial_pos _
  generalize ((edgesF A).card + 1).factorial = M at hI hF hMpos ⊢
  obtain ⟨h1, h2⟩ := num_den_le N (M * P) (Nat.mul_pos hMpos hPpos)
  unfold Bq
  refine encodeRat_lt _ (kA A) ?_ ?_
  · have hN' : N ≤ 2 ^ (Lq A + 2 + (edgesF A).card + ((edgesF A).card + 1) * ((edgesF A).card + 1)
        + 2 * Lq A * Lq A) := by
      calc N ≤ Lq A * (4 * (2 ^ (edgesF A).card * M) * P) := hI
        _ ≤ 2 ^ Lq A * (2 ^ 2 * (2 ^ (edgesF A).card *
              2 ^ (((edgesF A).card + 1) * ((edgesF A).card + 1))) * 2 ^ (2 * Lq A * Lq A)) := by
            gcongr
            · exact Nat.lt_two_pow_self.le
            · norm_num
        _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
    have : N < 2 ^ kA A := lt_of_le_of_lt hN' (Nat.pow_lt_pow_right (by norm_num) (by
      unfold kA; omega))
    omega
  · have hMP : M * P ≤ 2 ^ (((edgesF A).card + 1) * ((edgesF A).card + 1) + 2 * Lq A * Lq A) := by
      rw [pow_add]; exact Nat.mul_le_mul hF hP
    have : M * P < 2 ^ kA A := lt_of_le_of_lt hMP (Nat.pow_lt_pow_right (by norm_num) (by
      unfold kA; omega))
    omega

/-- The post-processing of the average reduction. -/
def postA (p : List (List Bool) × List Bool) : ℕ :=
  ((solH (Lq p.1) ((List.range (Lq p.1)).map fun s =>
      decodeRat (ofBits ((p.2.drop (s * Bq p.1)).take (Bq p.1))))).getD (tstar p.1) 0 *
    invW p.1).num.toNat

theorem W_eq_zero_of_gt (A : List (List Bool)) {t : ℕ} (ht : T A < t) : W A t = 0 := by
  unfold W
  rw [Finset.sum_eq_zero]
  intro C hC
  simp only [Finset.mem_filter, Finset.mem_powerset] at hC
  have := tau_le hC.1
  omega

theorem postA_correct (A : List (List Bool)) :
    postA (A, List.ofFn fun j : Fin (Lq A * Bq A) =>
      (count .avg (IA (A, j / Bq A))).testBit (j % Bq A)) = ZeroOnePermanent A := by
  unfold postA
  simp only
  have hvals : ∀ s < Lq A, ((List.range (Lq A)).map fun s =>
      decodeRat (ofBits (((List.ofFn fun j : Fin (Lq A * Bq A) =>
        (count .avg (IA (A, j / Bq A))).testBit (j % Bq A)).drop (s * Bq A)).take (Bq A)))).getD
        s 0 = ∑ t ∈ Finset.range (Lq A), 4 / ((s : ℚ) + 1 + t) * W A t := by
    intro s hs
    rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, List.getElem_range,
      chunk_ofFn (fun a b => (count .avg (IA (A, a))).testBit b) _ _ _ hs,
      ofBits_ofFn_testBit _ _ (count_IA_lt A s hs), IA, count_inst, decodeRat_encodeRat,
      shapley_avg]
    rfl
  obtain ⟨hlen, hsol⟩ := solH_eq (Lq A) (W A) _ hvals
  have hx : (solH (Lq A) ((List.range (Lq A)).map fun s =>
      decodeRat (ofBits (((List.ofFn fun j : Fin (Lq A * Bq A) =>
        (count .avg (IA (A, j / Bq A))).testBit (j % Bq A)).drop (s * Bq A)).take (Bq A))))).getD
        (tstar A) 0 = wt (edgesF A).card A.length * ZeroOnePermanent A := by
    rw [← W_tstar]
    by_cases ht : tstar A < Lq A
    · exact hsol _ ht
    · rw [List.getD_eq_default _ _ (by omega), W_eq_zero_of_gt A (by unfold Lq at ht; omega)]
  rw [hx]
  have : wt (edgesF A).card A.length * (ZeroOnePermanent A : ℚ) * invW A =
      (ZeroOnePermanent A : ℚ) := by
    have := wt_mul_invW A
    calc _ = (wt (edgesF A).card A.length * invW A) * (ZeroOnePermanent A : ℚ) := by ring
      _ = _ := by rw [this, one_mul]
  rw [this]
  simp

end Proof
