import Proof.Classify
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The gadget of the hardness reduction, as explicit vectors

From a subset-sum instance (weights `w i`, target `t`, all below `2 ^ P`), and a scale
`L > 2k`, the coordinates are `I ⊕ I ⊕ Fin 3`: one *item* coordinate and one *paired*
coordinate per item, two *threshold* coordinates and one *small* coordinate. With
`Q = 2 ^ P` and `M = 2 ^ (2P + 1)`:

* `g`: item `L(1+Q)wᵢ`, paired `0`, thresholds `L(M + t)`, small `L/2`;
* `h`: item `LQwᵢ`, paired `−Lwᵢ`, thresholds `LM`, small `0`;
* `x = 0`, the radius `ℓ = L(1+Q)t + L/4`, and extra points `p_j = (j+1)·e_small`.

`d(y,h) − d(y,g) ≥ 0` for some `y` in the ball iff some set of items weighs exactly `t`.
-/

namespace CF.Hard

open Spec

/-- The coordinates of the gadget. -/
abbrev Co (I : Type) : Type := I ⊕ I ⊕ Fin 3

variable {I : Type} [Fintype I] [DecidableEq I] (w : I → ℕ) (t P : ℕ) (L : ℝ)

/-- `2 ^ P`. -/
noncomputable def Qv (P : ℕ) : ℝ := (2 : ℝ) ^ P

/-- `2 ^ (2P+1)`. -/
noncomputable def Mv (P : ℕ) : ℝ := (2 : ℝ) ^ (2 * P + 1)

theorem Mv_eq (P : ℕ) : Mv P = 2 * Qv P ^ 2 := by
  unfold Mv Qv
  rw [← pow_mul, pow_succ]
  ring

/-- The point `g` (of `S⁺`). -/
noncomputable def gV : Co I → ℝ
  | .inl i => L * (1 + Qv P) * w i
  | .inr (.inl _) => 0
  | .inr (.inr c) => if c = 2 then L / 2 else L * (Mv P + t)

/-- The point `h` (of `S⁻`). -/
noncomputable def hV : Co I → ℝ
  | .inl i => L * Qv P * w i
  | .inr (.inl i) => -(L * w i)
  | .inr (.inr c) => if c = 2 then 0 else L * Mv P

/-- The extra point `p_j`. -/
noncomputable def pV (j : ℕ) : Co I → ℝ
  | .inr (.inr c) => if c = 2 then (j : ℝ) + 1 else 0
  | _ => 0

/-- The radius. -/
noncomputable def ellV : ℝ := L * (1 + Qv P) * t + L / 4

variable {w t P L}

theorem sum_co (f : Co I → ℝ) :
    ∑ c, f c = ∑ i, f (.inl i) + ∑ i, f (.inr (.inl i)) + f (.inr (.inr 0)) +
      f (.inr (.inr 1)) + f (.inr (.inr 2)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three]
  ring

theorem dist1_co (u v : Co I → ℝ) : dist1 u v = ∑ c, |u c - v c| :=
  finsum_eq_sum_of_fintype _

/-- The standing hypotheses on the data. -/
structure Hyp (w : I → ℕ) (t P k : ℕ) (L : ℝ) : Prop where
  hw : ∀ i, w i < 2 ^ P
  ht : t < 2 ^ P
  hL : 0 < L
  hkL : 2 * (k : ℝ) < L

variable {k : ℕ}

theorem Qv_pos : 0 < Qv P := by unfold Qv; positivity

theorem cast_lt_Qv {n : ℕ} (h : n < 2 ^ P) : (n : ℝ) + 1 ≤ Qv P := by
  unfold Qv
  have : n + 1 ≤ 2 ^ P := h
  exact_mod_cast this

/-- `2ℓ + k < LM`: the threshold coordinates keep `g` and `h` far from the ball. -/
theorem two_ell_lt (H : Hyp w t P k L) : 2 * ellV t P L + k < L * Mv P := by
  have ht := cast_lt_Qv H.ht
  have hQ := Qv_pos (P := P)
  rw [Mv_eq, ellV]
  have hL := H.hL
  have hk := H.hkL
  have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith [mul_le_mul_of_nonneg_left ht (le_of_lt hL),
    mul_le_mul_of_nonneg_left ht (mul_nonneg hL.le hQ.le)]

theorem ell_pos (H : Hyp w t P k L) : 0 < ellV t P L := by
  have := H.hL
  have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have := Qv_pos (P := P)
  unfold ellV
  positivity

/-- The norm of `y`. -/
theorem dist1_zero (y : Co I → ℝ) : dist1 (0 : Co I → ℝ) y = ∑ c, |y c| := by
  rw [dist1_co]
  simp [abs_sub_comm]

theorem abs_le_norm (y : Co I → ℝ) (c : Co I) : |y c| ≤ ∑ c, |y c| :=
  Finset.single_le_sum (f := fun c => |y c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)

/-- Far from the ball: `g` and `h` are at distance at least `LM − ℓ`. -/
theorem far_g (y : Co I → ℝ) (hy : ∑ c, |y c| ≤ ellV t P L) (H : Hyp w t P k L) :
    L * Mv P - ellV t P L ≤ dist1 y (gV w t P L) := by
  rw [dist1_co]
  have h1 : |y (.inr (.inr 0)) - gV w t P L (.inr (.inr 0))| ≤ ∑ c, |y c - gV w t P L c| :=
    Finset.single_le_sum (f := fun c => |y c - gV w t P L c|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)
  have h2 := abs_le_norm y (.inr (.inr 0))
  have h3 : gV w t P L (.inr (.inr 0)) = L * (Mv P + t) := by simp [gV]
  rw [h3] at h1
  have h0 : (0 : ℝ) ≤ L * t := mul_nonneg H.hL.le (Nat.cast_nonneg t)
  have h4 := neg_abs_le (y (.inr (.inr 0)))
  have h5 : L * (Mv P + t) - |y (.inr (.inr 0))| ≤ |y (.inr (.inr 0)) - L * (Mv P + t)| := by
    rw [abs_sub_comm]
    have := abs_sub_abs_le_abs_sub (L * (Mv P + t)) (y (.inr (.inr 0)))
    have h6 : |L * (Mv P + t)| = L * (Mv P + t) := by
      apply abs_of_nonneg
      have := H.hL
      have : 0 < Mv P := by unfold Mv; positivity
      positivity
    linarith
  nlinarith

theorem far_h (y : Co I → ℝ) (hy : ∑ c, |y c| ≤ ellV t P L) (H : Hyp w t P k L) :
    L * Mv P - ellV t P L ≤ dist1 y (hV w P L) := by
  rw [dist1_co]
  have h1 : |y (.inr (.inr 0)) - hV w P L (.inr (.inr 0))| ≤ ∑ c, |y c - hV w P L c| :=
    Finset.single_le_sum (f := fun c => |y c - hV w P L c|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)
  have h2 := abs_le_norm y (.inr (.inr 0))
  have h3 : hV w P L (.inr (.inr 0)) = L * Mv P := by simp [hV]
  rw [h3] at h1
  have h5 : L * Mv P - |y (.inr (.inr 0))| ≤ |y (.inr (.inr 0)) - L * Mv P| := by
    rw [abs_sub_comm]
    have := abs_sub_abs_le_abs_sub (L * Mv P) (y (.inr (.inr 0)))
    have h6 : |L * Mv P| = L * Mv P := by
      apply abs_of_nonneg
      have := H.hL
      have : 0 < Mv P := by unfold Mv; positivity
      positivity
    linarith
  linarith

/-- Near the ball: the extra points are at distance at most `ℓ + j + 1`. -/
theorem near_p (y : Co I → ℝ) (j : ℕ) :
    dist1 y (pV (I := I) j) ≤ ∑ c, |y c| + ((j : ℝ) + 1) := by
  rw [dist1_co, sum_co, sum_co (fun c => |y c|)]
  simp only [pV, Fin.isValue, sub_zero, Fin.reduceEq, ↓reduceIte,
    ↓reduceIte, Fin.isValue]
  have := abs_sub (y (.inr (.inr 2))) ((j : ℝ) + 1)
  have h0 : |(j : ℝ) + 1| = (j : ℝ) + 1 := abs_of_pos (by positivity)
  linarith

theorem p_closer_g (y : Co I → ℝ) (hy : ∑ c, |y c| ≤ ellV t P L) (H : Hyp w t P k L)
    {j : ℕ} (hj : j + 1 ≤ k) : dist1 y (pV j) < dist1 y (gV w t P L) := by
  have h1 := near_p y j
  have h2 := far_g y hy H
  have h3 := two_ell_lt H
  have h4 : ((j : ℝ) + 1) ≤ k := by exact_mod_cast hj
  linarith

theorem p_closer_h (y : Co I → ℝ) (hy : ∑ c, |y c| ≤ ellV t P L) (H : Hyp w t P k L)
    {j : ℕ} (hj : j + 1 ≤ k) : dist1 y (pV j) < dist1 y (hV w P L) := by
  have h1 := near_p y j
  have h2 := far_h y hy H
  have h3 := two_ell_lt H
  have h4 : ((j : ℝ) + 1) ≤ k := by exact_mod_cast hj
  linarith

/-! ### The difference of distances -/

/-- `d(y,h) − d(y,g)` coordinate by coordinate. -/
theorem diff_eq (y : Co I → ℝ) :
    dist1 y (hV w P L) - dist1 y (gV w t P L) =
      ∑ i, (|y (.inl i) - L * Qv P * w i| - |y (.inl i) - L * (1 + Qv P) * w i|) +
      ∑ i, (|y (.inr (.inl i)) + L * w i| - |y (.inr (.inl i))|) +
      (|y (.inr (.inr 0)) - L * Mv P| - |y (.inr (.inr 0)) - L * (Mv P + t)|) +
      (|y (.inr (.inr 1)) - L * Mv P| - |y (.inr (.inr 1)) - L * (Mv P + t)|) +
      (|y (.inr (.inr 2))| - |y (.inr (.inr 2)) - L / 2|) := by
  rw [dist1_co, dist1_co, sum_co, sum_co]
  simp only [hV, gV, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    ↓reduceIte, Fin.isValue, sub_zero,
    sub_neg_eq_add, Finset.sum_sub_distrib]
  ring

/-- On a threshold coordinate inside the ball the difference is `−Lt`. -/
theorem thr_eq (H : Hyp w t P k L) {s : ℝ} (hs : |s| ≤ ellV t P L) :
    |s - L * Mv P| - |s - L * (Mv P + t)| = -(L * t) := by
  have h3 := two_ell_lt H
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have he := ell_pos H
  have hsle : s ≤ L * Mv P := by
    have := le_abs_self s
    linarith
  have h0 : (0 : ℝ) ≤ L * t := mul_nonneg H.hL.le (Nat.cast_nonneg t)
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]
  ring

theorem item_le (H : Hyp w t P k L) (s : ℝ) (i : I) :
    |s - L * Qv P * w i| - |s - L * (1 + Qv P) * w i| ≤ L * w i := by
  have := abs_sub_abs_le_abs_sub (s - L * Qv P * w i) (s - L * (1 + Qv P) * w i)
  have h : s - L * Qv P * w i - (s - L * (1 + Qv P) * w i) = L * w i := by ring
  rw [h, abs_of_nonneg (mul_nonneg H.hL.le (Nat.cast_nonneg _))] at this
  exact this

theorem item_low (H : Hyp w t P k L) {s : ℝ} (i : I) (hs : s ≤ L * Qv P * w i) :
    |s - L * Qv P * w i| - |s - L * (1 + Qv P) * w i| = -(L * w i) := by
  have h0 : (0 : ℝ) ≤ L * w i := mul_nonneg H.hL.le (Nat.cast_nonneg _)
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]
  ring

theorem paired_le (H : Hyp w t P k L) (s : ℝ) (i : I) :
    |s + L * w i| - |s| ≤ L * w i := by
  have := abs_add_le s (L * w i)
  rw [abs_of_nonneg (mul_nonneg H.hL.le (Nat.cast_nonneg (w i)))] at this
  linarith

theorem small_le (H : Hyp w t P k L) (s : ℝ) : |s| - |s - L / 2| ≤ L / 2 := by
  have := abs_sub_abs_le_abs_sub s (s - L / 2)
  have h : s - (s - L / 2) = L / 2 := by ring
  rw [h, abs_of_pos (show (0:ℝ) < L / 2 by linarith [H.hL])] at this
  exact this

/-! ### The classifier on the gadget -/

/-- The set `S⁺`: `g` and the extra points `p_j`, `j < r − 1`. -/
noncomputable def SpV (w : I → ℕ) (t P : ℕ) (L : ℝ) (r : ℕ) : Set (Co I → ℝ) :=
  insert (gV w t P L) ((fun j => pV j) '' Set.Iio (r - 1))

/-- The set `S⁻`: `h` and the extra points `p_j`, `r − 1 ≤ j < 2r − 2`. -/
noncomputable def SnV (w : I → ℕ) (P : ℕ) (L : ℝ) (r : ℕ) : Set (Co I → ℝ) :=
  insert (hV w P L) ((fun j => pV j) '' Set.Ico (r - 1) (2 * r - 2))

theorem pV_inj : Function.Injective (fun j : ℕ => pV (I := I) j) := by
  intro j j' h
  have := congrFun h (.inr (.inr 2))
  simp only [pV, Fin.isValue, Fin.isValue] at this
  exact_mod_cast (add_right_cancel this)

theorem pV_ne_g (H : Hyp w t P k L) (j : ℕ) : pV (I := I) j ≠ gV w t P L := by
  intro h
  have := congrFun h (.inr (.inr 0))
  simp only [pV, gV, Fin.isValue, Fin.reduceEq, ↓reduceIte] at this
  have : 0 < Mv P := by unfold Mv; positivity
  have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have := H.hL
  nlinarith

theorem pV_ne_h (H : Hyp w t P k L) (j : ℕ) : pV (I := I) j ≠ hV w P L := by
  intro h
  have := congrFun h (.inr (.inr 0))
  simp only [pV, hV, Fin.isValue, Fin.reduceEq, ↓reduceIte] at this
  have : 0 < Mv P := by unfold Mv; positivity
  have := H.hL
  nlinarith

theorem g_ne_h (H : Hyp w t P k L) : gV (I := I) w t P L ≠ hV w P L := by
  intro h
  have := congrFun h (.inr (.inr 2))
  simp only [gV, hV, Fin.isValue, ↓reduceIte] at this
  linarith [H.hL]

variable {r : ℕ}

theorem SpV_finite : (SpV w t P L r).Finite :=
  ((Set.finite_Iio _).image _).insert _

theorem SnV_finite : (SnV w P L r).Finite :=
  ((Set.finite_Ico _ _).image _).insert _

theorem SpV_ncard (H : Hyp w t P k L) (hr : 1 ≤ r) : (SpV w t P L r).ncard = r := by
  rw [SpV, Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ pV_inj, Set.ncard_Iio, Nat.card_Iio]
  · omega
  · rintro ⟨j, -, hj⟩
    exact pV_ne_g H j hj

theorem SnV_ncard (H : Hyp w t P k L) (hr : 1 ≤ r) : (SnV w P L r).ncard = r := by
  rw [SnV, Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ pV_inj, Set.ncard_Ico, Nat.card_Ico]
  · omega
  · rintro ⟨j, -, hj⟩
    exact pV_ne_h H j hj

theorem SpV_SnV_disjoint (H : Hyp w t P k L) : Disjoint (SpV w t P L r) (SnV w P L r) := by
  rw [Set.disjoint_left]
  rintro v hv hv'
  rcases hv with rfl | ⟨j, hj, rfl⟩ <;> rcases hv' with h | ⟨j', hj', h⟩
  · exact g_ne_h H h
  · exact pV_ne_g H j' h
  · exact pV_ne_h H j h
  · have := pV_inj h
    subst this
    simp only [Set.mem_Iio] at hj
    simp only [Set.mem_Ico] at hj'
    omega

/-- On the ball, the classifier compares `d(y, g)` and `d(y, h)`. -/
theorem knn_iff (H : Hyp w t P k L) (hk : k + 1 = 2 * r) (y : Co I → ℝ)
    (hy : ∑ c, |y c| ≤ ellV t P L) :
    knnPos k (SpV w t P L r) (SnV w P L r) y ↔ dist1 y (gV w t P L) ≤ dist1 y (hV w P L) := by
  have hr : 1 ≤ r := by omega
  rw [CF.knnPos_iff_of_disjoint hk SpV_finite SnV_finite (SpV_ncard H hr) (SnV_ncard H hr)
    (SpV_SnV_disjoint H)]
  constructor
  · rintro ⟨z, hz, hzd⟩
    have hg := hzd _ (Set.mem_insert _ _)
    rcases hz with rfl | ⟨j, hj, rfl⟩
    · exact hg
    · simp only [Set.mem_Ico] at hj
      exact absurd hg (not_le.mpr (p_closer_g y hy H (by omega)))
  · intro hgh
    refine ⟨hV w P L, Set.mem_insert _ _, fun u hu => ?_⟩
    rcases hu with rfl | ⟨j, hj, rfl⟩
    · exact hgh
    · simp only [Set.mem_Iio] at hj
      exact (p_closer_h y hy H (by omega)).le

/-! ### The equivalence with subset sum -/

theorem norm_zero_le (H : Hyp w t P k L) : ∑ c, |(0 : Co I → ℝ) c| ≤ ellV t P L := by
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
  exact (ell_pos H).le

/-- At `x = 0` the classifier says `0`. -/
theorem not_knn_zero (H : Hyp w t P k L) (hk : k + 1 = 2 * r) :
    ¬ knnPos k (SpV w t P L r) (SnV w P L r) (0 : Co I → ℝ) := by
  rw [knn_iff H hk _ (norm_zero_le H), not_le, ← sub_neg, diff_eq]
  have hs : ∀ c, |(0 : Co I → ℝ) c| ≤ ellV t P L := fun c => by
    simpa using (ell_pos H).le
  rw [thr_eq H (hs _), thr_eq H (hs _)]
  simp only [Pi.zero_apply, zero_sub, abs_neg, abs_zero, zero_add]
  have h1 : ∀ i : I, |L * Qv P * w i| - |L * (1 + Qv P) * w i| = -(L * w i) := by
    intro i
    have := H.hL
    have := Qv_pos (P := P)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    ring
  have h2 : ∀ i : I, |L * w i| = L * w i := fun i =>
    abs_of_nonneg (mul_nonneg H.hL.le (Nat.cast_nonneg _))
  simp only [h1, h2, sub_zero, Finset.sum_neg_distrib, abs_of_pos (half_pos H.hL)]
  have h0 : (0 : ℝ) ≤ L * t := mul_nonneg H.hL.le (Nat.cast_nonneg t)
  linarith [H.hL]

theorem sum_ite_mem_add {S : Finset I} {f g : I → ℝ} :
    ∑ i, (if i ∈ S then f i else g i) = ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, g i := by
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [show Finset.filter (fun i => i ∉ S) Finset.univ = Sᶜ by ext; simp]

/-- The witness built from a set of items. -/
noncomputable def witness (w : I → ℕ) (P : ℕ) (L : ℝ) (S : Finset I) : Co I → ℝ
  | .inl i => if i ∈ S then L * (1 + Qv P) * w i else 0
  | .inr (.inl _) => 0
  | .inr (.inr c) => if c = 2 then L / 4 else 0

theorem witness_norm (H : Hyp w t P k L) (S : Finset I) (hS : ∑ i ∈ S, w i = t) :
    ∑ c, |witness w P L S c| = ellV t P L := by
  rw [sum_co]
  simp only [witness, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    ↓reduceIte, Fin.isValue, abs_zero,
    Finset.sum_const_zero, add_zero]
  have hL := H.hL
  have hQ := Qv_pos (P := P)
  rw [abs_of_pos (by positivity : (0 : ℝ) < L / 4)]
  have : ∀ i, |if i ∈ S then L * (1 + Qv P) * w i else 0| =
      if i ∈ S then L * (1 + Qv P) * w i else 0 := by
    intro i
    split_ifs
    · exact abs_of_nonneg (by positivity)
    · exact abs_zero
  simp only [this, Finset.sum_ite_mem, Finset.univ_inter]
  rw [← Finset.mul_sum, ellV]
  have : (∑ i ∈ S, (w i : ℝ)) = t := by exact_mod_cast hS
  rw [this]

theorem witness_diff (H : Hyp w t P k L) (S : Finset I) (hS : ∑ i ∈ S, w i = t) :
    dist1 (witness w P L S) (hV w P L) - dist1 (witness w P L S) (gV w t P L) = 0 := by
  have hn := witness_norm H S hS
  have hc : ∀ c, |witness w P L S c| ≤ ellV t P L := fun c => hn ▸ abs_le_norm _ c
  rw [diff_eq, thr_eq H (hc (.inr (.inr 0))), thr_eq H (hc (.inr (.inr 1)))]
  simp only [witness, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    ↓reduceIte, Fin.isValue, zero_add,
    abs_zero, sub_zero]
  have hL := H.hL
  have hQ := Qv_pos (P := P)
  have h1 : ∀ i, (|(if i ∈ S then L * (1 + Qv P) * w i else 0) - L * Qv P * w i| -
      |(if i ∈ S then L * (1 + Qv P) * w i else 0) - L * (1 + Qv P) * w i|) =
      if i ∈ S then L * w i else -(L * w i) := by
    intro i
    have h0 : (0 : ℝ) ≤ L * w i := mul_nonneg hL.le (Nat.cast_nonneg _)
    split_ifs
    · rw [abs_of_nonneg (by nlinarith), sub_self, abs_zero]
      ring
    · rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      ring
  have h2 : ∀ i : I, |L * w i| = L * w i := fun i =>
    abs_of_nonneg (mul_nonneg hL.le (Nat.cast_nonneg _))
  simp only [h1, h2]
  rw [abs_of_pos (by positivity : (0 : ℝ) < L / 4),
    abs_of_neg (by linarith : L / 4 - L / 2 < 0)]
  have hsplit : ∑ i, (if i ∈ S then L * w i else -(L * w i)) =
      2 * (L * ∑ i ∈ S, (w i : ℝ)) - L * ∑ i, (w i : ℝ) := by
    rw [sum_ite_mem_add, Finset.sum_neg_distrib]
    have := Finset.sum_add_sum_compl S (fun i => L * (w i : ℝ))
    simp only [← Finset.mul_sum] at this ⊢
    linarith
  rw [hsplit]
  have : (∑ i ∈ S, (w i : ℝ)) = t := by exact_mod_cast hS
  rw [this, ← Finset.mul_sum]
  ring

/-- **Correctness of the gadget.** -/
theorem gadget_iff (H : Hyp w t P k L) (hk : k + 1 = 2 * r) :
    (∃ y : Co I → ℝ, dist1 (0 : Co I → ℝ) y ≤ ellV t P L ∧
      ¬ (knnPos k (SpV w t P L r) (SnV w P L r) 0 ↔
        knnPos k (SpV w t P L r) (SnV w P L r) y)) ↔
      ∃ S : Finset I, ∑ i ∈ S, w i = t := by
  constructor
  · rintro ⟨y, hy, hc⟩
    rw [dist1_zero] at hy
    have hpos : knnPos k (SpV w t P L r) (SnV w P L r) y := by
      by_contra hn
      exact hc (iff_of_false (not_knn_zero H hk) hn)
    rw [knn_iff H hk y hy, ← sub_nonneg, diff_eq,
      thr_eq H ((abs_le_norm y (.inr (.inr 0))).trans hy),
      thr_eq H ((abs_le_norm y (.inr (.inr 1))).trans hy)] at hpos
    classical
    let S : Finset I := Finset.univ.filter fun i => L * Qv P * w i < y (.inl i)
    refine ⟨S, ?_⟩
    have hL := H.hL
    have hQ := Qv_pos (P := P)
    -- the value bound: `2 L w(S) − 2 L t + L/2 ≥ 0`
    have hitem : ∀ i, |y (.inl i) - L * Qv P * w i| - |y (.inl i) - L * (1 + Qv P) * w i| ≤
        if i ∈ S then L * w i else -(L * w i) := by
      intro i
      split_ifs with hi
      · exact item_le H _ i
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact (item_low H i hi).le
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hitem i
    have hsum2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      paired_le H (y (.inr (.inl i))) i
    have hsm := small_le H (y (.inr (.inr 2)))
    rw [sum_ite_mem_add, Finset.sum_neg_distrib] at hsum1
    have hcompl : ∑ i ∈ Sᶜ, L * (w i : ℝ) = ∑ i, L * (w i : ℝ) - ∑ i ∈ S, L * (w i : ℝ) := by
      rw [← Finset.sum_add_sum_compl S (fun i => L * (w i : ℝ))]
      ring
    rw [hcompl] at hsum1
    have hval : (t : ℝ) ≤ ∑ i ∈ S, (w i : ℝ) + 1 / 4 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
      rw [← Finset.mul_sum] at hsum2
      nlinarith
    -- the weight bound: `L Q w(S) ≤ ℓ`
    have hwt : L * Qv P * ∑ i ∈ S, (w i : ℝ) ≤ ellV t P L := by
      refine le_trans ?_ hy
      rw [sum_co]
      have h1 : ∑ i ∈ S, L * Qv P * (w i : ℝ) ≤ ∑ i, |y (.inl i)| := by
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ => abs_nonneg _)
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi.le.trans (le_abs_self _)
      rw [Finset.mul_sum]
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (y (.inr (.inl i))))
      have := abs_nonneg (y (.inr (.inr 0)))
      have := abs_nonneg (y (.inr (.inr 1)))
      have := abs_nonneg (y (.inr (.inr 2)))
      linarith
    have ht := cast_lt_Qv H.ht
    have hcast : (∑ i ∈ S, (w i : ℝ)) = ((∑ i ∈ S, w i : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast] at hval hwt
    set W := ∑ i ∈ S, w i
    have hge : t ≤ W := by
      by_contra h
      have : (W : ℝ) + 1 ≤ t := by exact_mod_cast (not_le.mp h)
      linarith
    have hle : W ≤ t := by
      by_contra h
      have h' : (t : ℝ) + 1 ≤ W := by exact_mod_cast (not_le.mp h)
      rw [ellV] at hwt
      have : L * Qv P * ((t : ℝ) + 1) ≤ L * Qv P * W :=
        mul_le_mul_of_nonneg_left h' (by positivity)
      nlinarith
    exact le_antisymm hle hge
  · rintro ⟨S, hS⟩
    refine ⟨witness w P L S, ?_, ?_⟩
    · rw [dist1_zero, witness_norm H S hS]
    · have hn := witness_norm H S hS
      refine fun h => not_knn_zero H hk (h.mpr ?_)
      rw [knn_iff H hk _ hn.le, ← sub_nonneg, witness_diff H S hS]

end CF.Hard
