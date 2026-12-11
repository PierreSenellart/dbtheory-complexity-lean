import Proof.Reduction
import Proof.Sound

/-!
# Correctness of the reduction from Partition
-/

namespace Proof

open Problem Cslib.Complexity

/-! ### Partition as a choice of coordinates -/

theorem sum_fin_cons {α M : Type*} [AddCommMonoid M] (b : α) (l : List α)
    (f : Fin (b :: l).length → M) :
    ∑ i, f i = f ⟨0, by simp⟩ + ∑ i : Fin l.length, f i.succ :=
  Fin.sum_univ_succ (n := l.length) f

theorem exists_sublist_iff (a : List ℕ) (P : ℕ → Prop) :
    (∃ s, List.Sublist s a ∧ P s.sum) ↔
      ∃ t : Fin a.length → Bool, P (∑ i, if t i then a.getD i 0 else 0) := by
  induction a generalizing P with
  | nil => simp
  | cons b l ih =>
    simp only [List.sublist_cons_iff]
    constructor
    · rintro ⟨s, hs | ⟨r, rfl, hr⟩, hP⟩
      · obtain ⟨t, ht⟩ := (ih P).1 ⟨s, hs, hP⟩
        refine ⟨Fin.cons false t, ?_⟩
        rw [sum_fin_cons]
        simpa using ht
      · obtain ⟨t, ht⟩ := (ih (fun x => P (b + x))).1 ⟨r, hr, by simpa using hP⟩
        refine ⟨Fin.cons true t, ?_⟩
        rw [sum_fin_cons]
        simpa using ht
    · rintro ⟨t, ht⟩
      rw [sum_fin_cons] at ht
      cases h0 : t 0
      · obtain ⟨s, hs, hP⟩ := (ih P).2 ⟨Fin.tail t, by simpa [h0, Fin.tail] using ht⟩
        exact ⟨s, Or.inl hs, hP⟩
      · obtain ⟨s, hs, hP⟩ := (ih (fun x => P (b + x))).2
          ⟨Fin.tail t, by simpa [h0, Fin.tail] using ht⟩
        exact ⟨b :: s, Or.inr ⟨s, rfl, hs⟩, by simpa using hP⟩

theorem mem_Partition_iff_choice (a : List ℕ) :
    a ∈ Partition ↔ ∃ t : Fin a.length → Bool,
      2 * (∑ i, if t i then a.getD i 0 else 0) = a.sum := by
  rw [mem_Partition_iff_sublist]
  exact exists_sublist_iff a (fun x => 2 * x = a.sum)

theorem sum_getD (a : List ℕ) : ∑ i : Fin a.length, a.getD i 0 = a.sum := by
  rw [← Fin.sum_univ_getElem a]
  exact Finset.sum_congr rfl fun i _ => List.getD_eq_getElem _ _ i.isLt

/-! ### Coordinates of the reduced instance -/

theorem getD_map_zero {f : ℕ → ℚ} (hf : f 0 = 0) (a : List ℕ) (j : ℕ) :
    (a.map f).getD j 0 = f (a.getD j 0) := by
  rw [← hf, List.getD_map]

theorem toVec_cons_zero {n : ℕ} (c : ℚ) (l : List ℚ) : toVec (n + 1) (c :: l) 0 = c := rfl

theorem toVec_cons_succ {n : ℕ} (c : ℚ) (l : List ℚ) (j : Fin n) :
    toVec (n + 1) (c :: l) j.succ = toVec n l j := rfl

theorem l1Dist_cons {n : ℕ} (z : Fin (n + 1) → ℝ) (c : ℚ) (l : List ℚ) :
    l1Dist z (toVec (n + 1) (c :: l)) = |z 0 - c| + ∑ j : Fin n, |z j.succ - toVec n l j| := by
  unfold l1Dist
  rw [Fin.sum_univ_succ]
  rfl

theorem l1Dist_cons' {n : ℕ} (z : Fin (n + 1) → ℝ) (c : ℚ) (l : List ℚ) :
    l1Dist (toVec (n + 1) (c :: l)) z = |c - z 0| + ∑ j : Fin n, |toVec n l j - z j.succ| := by
  unfold l1Dist
  rw [Fin.sum_univ_succ]
  rfl

section Coords

variable (k : ℕ) (a : List ℕ)

theorem toVec_g (j : Fin a.length) :
    toVec a.length (a.map (fun ai => ((2 * a.sum * ai : ℕ) : ℚ))) j =
      2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) := by
  rw [toVec_apply, getD_map_zero (by simp)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]

theorem toVec_h (j : Fin a.length) :
    toVec a.length (a.map (fun ai => ((2 * a.sum * ai - ai : ℕ) : ℚ))) j =
      2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ) := by
  rw [toVec_apply, getD_map_zero (by simp)]
  have : a.getD j 0 ≤ 2 * a.sum * a.getD j 0 := by
    rcases Nat.eq_zero_or_pos (a.getD j 0) with h | h
    · rw [h]; simp
    · have hs : 0 < a.sum := by
        rcases List.getD_mem_or a j 0 with hm | hm
        · exact lt_of_lt_of_le h (List.le_sum_of_mem hm)
        · omega
      nlinarith
  simp only [Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_natCast]

theorem toVec_zero (j : Fin a.length) : toVec a.length (a.map (fun _ => (0 : ℚ))) j = 0 := by
  rw [toVec_apply, getD_map_zero (f := fun _ => (0 : ℚ)) rfl]
  simp

end Coords

/-! ### The reduction -/

section Main

variable {k : ℕ} (a : List ℕ)

theorem half_eq (hk : Odd k) : 1 + k / 2 = (k + 1) / 2 := by
  obtain ⟨j, rfl⟩ := hk
  omega

theorem filler_length (j : ℕ) : (filler a j).length = a.length + 1 := by simp [filler]

theorem mem_Spos {v : List ℚ} :
    v ∈ (redData k a).1 ↔ v = gvec k a ∨ ∃ j < k / 2, v = filler a (j + 1) := by
  simp [redData, eq_comm]

theorem mem_Sneg {v : List ℚ} :
    v ∈ (redData k a).2.1 ↔ v = hvec k a ∨ ∃ j < k / 2, v = filler a (j + k / 2 + 1) := by
  simp [redData, eq_comm]

theorem head_filler (j : ℕ) : (filler a j).head? = some (-(j : ℚ)) := rfl

theorem head_gvec : (gvec k a).head? = some ((2 * a.sum * a.sum + k : ℕ) : ℚ) := rfl

theorem head_hvec : (hvec k a).head? = some ((2 * a.sum * a.sum + k : ℕ) : ℚ) := rfl

theorem gvec_ne_hvec (hA : 0 < a.sum) : gvec k a ≠ hvec k a := by
  intro h
  simp only [gvec, hvec, List.cons.injEq, true_and] at h
  have : ∀ ai ∈ a, ai = 0 := by
    intro ai hai
    have := List.map_inj_left.1 h ai hai
    simp only [Nat.cast_inj] at this
    have h2 : ai ≤ 2 * a.sum * ai := by nlinarith
    omega
  have : a.sum = 0 := List.sum_eq_zero this
  omega

theorem filler_inj {i j : ℕ} (h : filler a i = filler a j) : i = j := by
  have := congrArg List.head? h
  simp only [head_filler, Option.some.injEq, neg_inj, Nat.cast_inj] at this
  exact this

theorem gvec_ne_filler (j : ℕ) (hj : 0 < j) : gvec k a ≠ filler a j := by
  intro h
  have := congrArg List.head? h
  rw [head_gvec, head_filler, Option.some.injEq] at this
  have h1 : (0 : ℚ) ≤ ((2 * a.sum * a.sum + k : ℕ) : ℚ) := by positivity
  have h2 : (0 : ℚ) < j := by exact_mod_cast hj
  linarith

theorem hvec_ne_filler (j : ℕ) (hj : 0 < j) : hvec k a ≠ filler a j := by
  intro h
  have := congrArg List.head? h
  rw [head_hvec, head_filler, Option.some.injEq] at this
  have h1 : (0 : ℚ) ≤ ((2 * a.sum * a.sum + k : ℕ) : ℚ) := by positivity
  have h2 : (0 : ℚ) < j := by exact_mod_cast hj
  linarith

theorem red_lenP : ∀ v ∈ (redData k a).1, v.length = a.length + 1 := by
  intro v hv
  rcases (mem_Spos a).1 hv with rfl | ⟨j, _, rfl⟩
  · simp [gvec]
  · exact filler_length a _

theorem red_lenN : ∀ v ∈ (redData k a).2.1, v.length = a.length + 1 := by
  intro v hv
  rcases (mem_Sneg a).1 hv with rfl | ⟨j, _, rfl⟩
  · simp [hvec]
  · exact filler_length a _

theorem red_nodupP : (redData k a).1.Nodup := by
  simp only [redData]
  refine List.nodup_cons.2 ⟨?_, ?_⟩
  · simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro j _ h
    exact gvec_ne_filler a (j + 1) (by omega) h.symm
  · exact (List.nodup_range).map fun i j h => by have := filler_inj a h; omega

theorem red_nodupN : (redData k a).2.1.Nodup := by
  simp only [redData]
  refine List.nodup_cons.2 ⟨?_, ?_⟩
  · simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro j _ h
    exact hvec_ne_filler a _ (by omega) h.symm
  · exact (List.nodup_range).map fun i j h => by have := filler_inj a h; omega

theorem red_lengthP (hk : Odd k) : (redData k a).1.length = (k + 1) / 2 := by
  simp [redData, ← half_eq hk]
  omega

theorem red_lengthN (hk : Odd k) : (redData k a).2.1.length = (k + 1) / 2 := by
  simp [redData, ← half_eq hk]
  omega

theorem red_disj (hA : 0 < a.sum) : ∀ v ∈ (redData k a).1, v ∉ (redData k a).2.1 := by
  intro v hv hv'
  rcases (mem_Spos a).1 hv with rfl | ⟨j, hj, rfl⟩ <;>
    rcases (mem_Sneg a).1 hv' with h | ⟨j', hj', h⟩
  · exact gvec_ne_hvec a hA h
  · exact gvec_ne_filler a _ (by omega) h
  · exact hvec_ne_filler a _ (by omega) h.symm
  · have := filler_inj a h
    omega

theorem red_wf (hk : Odd k) (hA : 0 < a.sum) : WellFormed k (red k a) := by
  have hdim : (red k a).dim = a.length + 1 := by simp [red, ofData, redData, Instance.dim]
  have hlenP : ∀ v ∈ (red k a).Spos, v.length = (red k a).dim := by
    rw [hdim]; exact red_lenP a
  have hlenN : ∀ v ∈ (red k a).Sneg, v.length = (red k a).dim := by
    rw [hdim]; exact red_lenN a
  have hPl := red_lengthP a hk
  have hNl := red_lengthN a hk
  refine ⟨by omega, hlenP, hlenN, red_nodupP a, red_nodupN a, hPl, hNl, ?_, ?_⟩
  · rw [Set.ncard_union_eq (disjoint_toSet hlenP hlenN (red_disj a hA)) (toSet_finite _)
      (toSet_finite _), ncard_toSet (S := (red k a).Spos) (red_nodupP a) hlenP,
      ncard_toSet (S := (red k a).Sneg) (red_nodupN a) hlenN]
    change (redData k a).1.length + (redData k a).2.1.length ≥ k
    rw [hPl, hNl, ← two_mul, odd_two_mul_half hk]
    omega
  · simp only [red, ofData, redData]
    have : (0 : ℚ) < ((a.sum * a.sum : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hA hA
    exact this

/-! ### Distances in the reduced instance -/

theorem dist_g (z : Fin (a.length + 1) → ℝ) :
    l1Dist z (toVec (a.length + 1) (gvec k a)) =
      |z 0 - ((2 * a.sum * a.sum + k : ℕ) : ℝ)| +
        ∑ j : Fin a.length, |z j.succ - 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ)| := by
  rw [gvec, l1Dist_cons]
  simp only [toVec_g, Rat.cast_natCast]

theorem dist_h (z : Fin (a.length + 1) → ℝ) :
    l1Dist z (toVec (a.length + 1) (hvec k a)) =
      |z 0 - ((2 * a.sum * a.sum + k : ℕ) : ℝ)| +
        ∑ j : Fin a.length,
          |z j.succ - (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ))| := by
  rw [hvec, l1Dist_cons]
  simp only [toVec_h, Rat.cast_natCast]

theorem dist_filler (z : Fin (a.length + 1) → ℝ) (j : ℕ) :
    l1Dist z (toVec (a.length + 1) (filler a j)) = |z 0 + j| + ∑ i : Fin a.length, |z i.succ| := by
  rw [filler, l1Dist_cons]
  simp only [toVec_zero, sub_zero, Rat.cast_neg, Rat.cast_natCast, sub_neg_eq_add]

theorem toVec_x : toVec (a.length + 1) ((0 : ℚ) :: a.map (fun _ => (0 : ℚ))) = 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [toVec_cons_succ, toVec_zero]
    rfl

theorem norm_eq (z : Fin (a.length + 1) → ℝ) :
    l1Dist (toVec (a.length + 1) ((0 : ℚ) :: a.map (fun _ => (0 : ℚ)))) z =
      |z 0| + ∑ i : Fin a.length, |z i.succ| := by
  rw [toVec_x, l1Dist, Fin.sum_univ_succ]
  simp

theorem filler_lt (z : Fin (a.length + 1) → ℝ)
    (hz : |z 0| + ∑ i : Fin a.length, |z i.succ| ≤ (a.sum : ℝ) * a.sum) (j : ℕ) (hj : j < k)
    (v : List ℚ) (hv : v = gvec k a ∨ v = hvec k a) :
    l1Dist z (toVec (a.length + 1) (filler a j)) < l1Dist z (toVec (a.length + 1) v) := by
  rw [dist_filler]
  have h1 : |z 0 + j| ≤ |z 0| + j := by
    have := abs_add_le (z 0) (j : ℝ)
    rwa [Nat.abs_cast] at this
  have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have hM : ((2 * a.sum * a.sum + k : ℕ) : ℝ) = 2 * (a.sum : ℝ) * a.sum + k := by push_cast; ring
  have h3 : (a.sum : ℝ) * a.sum + k ≤ |z 0 - ((2 * a.sum * a.sum + k : ℕ) : ℝ)| := by
    rw [hM, abs_sub_comm]
    have := le_abs_self (2 * (a.sum : ℝ) * a.sum + k - z 0)
    have h4 : z 0 ≤ |z 0| := le_abs_self _
    have h5 : 0 ≤ ∑ i : Fin a.length, |z i.succ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  rcases hv with rfl | rfl
  · rw [dist_g]
    have := Finset.sum_nonneg (s := Finset.univ) fun (i : Fin a.length) _ =>
      abs_nonneg (z i.succ - 2 * (a.sum : ℝ) * (a.getD i 0 : ℝ))
    linarith
  · rw [dist_h]
    have := Finset.sum_nonneg (s := Finset.univ) fun (i : Fin a.length) _ =>
      abs_nonneg (z i.succ - (2 * (a.sum : ℝ) * (a.getD i 0 : ℝ) - (a.getD i 0 : ℝ)))
    linarith

theorem knn_red (hk : Odd k) (hA : 0 < a.sum) (z : Fin (a.length + 1) → ℝ)
    (hz : |z 0| + ∑ i : Fin a.length, |z i.succ| ≤ (a.sum : ℝ) * a.sum) :
    knnPositive k (toSet (a.length + 1) (redData k a).1) (toSet (a.length + 1) (redData k a).2.1) z
      ↔ l1Dist z (toVec (a.length + 1) (gvec k a)) ≤
        l1Dist z (toVec (a.length + 1) (hvec k a)) := by
  have hodd := odd_two_mul_half hk
  rw [knnPositive_iff hk (toSet_finite _) (toSet_finite _)
    ((ncard_toSet (red_nodupP a) (red_lenP a)).trans (red_lengthP a hk))
    ((ncard_toSet (red_nodupN a) (red_lenN a)).trans (red_lengthN a hk))
    (disjoint_toSet (red_lenP a) (red_lenN a) (red_disj a hA))]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    have hg := h _ ⟨gvec k a, (mem_Spos a).2 (Or.inl rfl), rfl⟩
    rcases (mem_Sneg a).1 hq with rfl | ⟨j, hj, rfl⟩
    · exact hg
    · exact absurd hg (not_le.2 (filler_lt a z hz _ (by omega) _ (Or.inl rfl)))
  · intro h
    refine ⟨_, ⟨hvec k a, (mem_Sneg a).2 (Or.inl rfl), rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rcases (mem_Spos a).1 hp with rfl | ⟨j, hj, rfl⟩
    · exact h
    · exact (filler_lt a z hz _ (by omega) _ (Or.inr rfl)).le

theorem sum_ite_getD (t : Fin a.length → Bool) :
    ∑ j : Fin a.length, (if t j then (a.getD j 0 : ℝ) else -(a.getD j 0 : ℝ)) =
      2 * ((∑ j : Fin a.length, if t j then a.getD j 0 else 0 : ℕ) : ℝ) - a.sum := by
  rw [← sum_getD a]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The forward direction of the paper's argument: a counterfactual explanation in the ball
yields a partition, with `T` the coordinates beyond the left endpoint `h̄ᵢ`. -/
theorem partition_of_point (hA : 0 < a.sum) (y : Fin (a.length + 1) → ℝ)
    (hball : |y 0| + ∑ i : Fin a.length, |y i.succ| ≤ (a.sum : ℝ) * a.sum)
    (hky : ∑ j : Fin a.length, |y j.succ - 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ)| ≤
      ∑ j : Fin a.length, |y j.succ - (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ))|) :
    ∃ t : Fin a.length → Bool, 2 * (∑ i, if t i then a.getD i 0 else 0) = a.sum := by
  have hA1 : (1 : ℝ) ≤ (a.sum : ℝ) := by exact_mod_cast hA
  have har : ∀ j : Fin a.length, (0 : ℝ) ≤ (a.getD j 0 : ℝ) := fun j => Nat.cast_nonneg _
  let t : Fin a.length → Bool := fun j =>
    decide (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ) < y j.succ)
  refine ⟨t, ?_⟩
  set s : ℕ := ∑ i, if t i then a.getD i 0 else 0 with hs
  have hφ : ∀ j : Fin a.length,
      |y j.succ - (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ))| -
        |y j.succ - 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ)| ≤
        if t j then (a.getD j 0 : ℝ) else -(a.getD j 0 : ℝ) := by
    intro j
    by_cases htj : t j
    · rw [if_pos htj]
      have := abs_sub_abs_le_abs_sub (y j.succ - (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) -
        (a.getD j 0 : ℝ))) (y j.succ - 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ))
      rw [show y j.succ - (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ)) -
          (y j.succ - 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ)) = (a.getD j 0 : ℝ) by ring,
        abs_of_nonneg (har j)] at this
      exact this
    · rw [if_neg htj]
      simp only [t, decide_eq_true_eq, not_lt] at htj
      have h1 : 0 ≤ (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ)) - y j.succ := by
        linarith
      have h2 : 0 ≤ 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - y j.succ := by nlinarith [har j]
      rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg h2]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hφ j
  rw [Finset.sum_sub_distrib, sum_ite_getD a t] at hsum
  have hlow : a.sum ≤ 2 * s := by
    have : (a.sum : ℝ) ≤ 2 * (s : ℝ) := by linarith
    exact_mod_cast this
  have hsA : s ≤ a.sum := by
    rw [hs, ← sum_getD a]
    exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
  have hup : 2 * s ≤ a.sum := by
    by_contra hcon
    have h2s : (a.sum : ℝ) + 1 ≤ 2 * (s : ℝ) := by
      have : a.sum + 1 ≤ 2 * s := by omega
      exact_mod_cast this
    obtain ⟨j₀, hj₀⟩ : ∃ j, t j = true := by
      by_contra hno
      push Not at hno
      have : s = 0 := by
        rw [hs]
        exact Finset.sum_eq_zero fun j _ => by simp [hno j]
      omega
    have hlt : ∑ j : Fin a.length,
        (if t j then (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ)) else 0) <
          ∑ j : Fin a.length, |y j.succ| := by
      apply Finset.sum_lt_sum
      · intro j _
        split_ifs with htj
        · simp only [t, decide_eq_true_eq] at htj
          exact htj.le.trans (le_abs_self _)
        · exact abs_nonneg _
      · refine ⟨j₀, Finset.mem_univ _, ?_⟩
        rw [if_pos hj₀]
        have := hj₀
        simp only [t, decide_eq_true_eq] at this
        exact this.trans_le (le_abs_self _)
    have heq : ∑ j : Fin a.length,
        (if t j then (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ)) else 0) =
          (2 * (a.sum : ℝ) - 1) * (s : ℝ) := by
      rw [hs]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hy0 : 0 ≤ |y 0| := abs_nonneg _
    have hsA' : (s : ℝ) ≤ (a.sum : ℝ) := by exact_mod_cast hsA
    nlinarith
  omega

theorem sum_abs_choice (t : Fin a.length → Bool) :
    ∑ i : Fin a.length, |if t i then 2 * (a.sum : ℝ) * (a.getD i 0 : ℝ) else 0| =
      2 * (a.sum : ℝ) * ((∑ i, if t i then a.getD i 0 else 0 : ℕ) : ℝ) := by
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · simp

theorem core_iff (hk : Odd k) (hA : 0 < a.sum) :
    (∃ y : Fin (a.length + 1) → ℝ,
      l1Dist (toVec (a.length + 1) (redData k a).2.2.1) y ≤ ((redData k a).2.2.2 : ℝ) ∧
      IsCounterfactual k (toSet (a.length + 1) (redData k a).1)
        (toSet (a.length + 1) (redData k a).2.1) (toVec (a.length + 1) (redData k a).2.2.1) y) ↔
    ∃ t : Fin a.length → Bool, 2 * (∑ i, if t i then a.getD i 0 else 0) = a.sum := by
  have hAr : (0 : ℝ) < a.sum := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ (a.sum : ℝ) := by exact_mod_cast hA
  have har : ∀ j : Fin a.length, (0 : ℝ) ≤ (a.getD j 0 : ℝ) := fun j => Nat.cast_nonneg _
  have hell : (((redData k a).2.2.2 : ℚ) : ℝ) = (a.sum : ℝ) * a.sum := by
    show (((a.sum * a.sum : ℕ) : ℚ) : ℝ) = _
    rw [Rat.cast_natCast, Nat.cast_mul]
  have hsr : ∑ j : Fin a.length, ((a.getD j 0 : ℕ) : ℝ) = (a.sum : ℝ) := by
    exact_mod_cast sum_getD a
  have hx0 : ¬ knnPositive k (toSet (a.length + 1) (redData k a).1)
      (toSet (a.length + 1) (redData k a).2.1) (toVec (a.length + 1) (redData k a).2.2.1) := by
    have hz : |(toVec (a.length + 1) (redData k a).2.2.1) 0| +
        ∑ i : Fin a.length, |(toVec (a.length + 1) (redData k a).2.2.1) i.succ| ≤
          (a.sum : ℝ) * a.sum := by
      simp only [redData, toVec_x, Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero]
      positivity
    rw [knn_red a hk hA _ hz]
    simp only [redData, toVec_x, dist_g, dist_h, Pi.zero_apply, zero_sub, abs_neg]
    intro h
    have e1 : ∑ j : Fin a.length, |2 * (a.sum : ℝ) * (a.getD j 0 : ℝ)| =
        2 * (a.sum : ℝ) * a.sum := by
      rw [Finset.sum_congr rfl fun j _ => abs_of_nonneg (by have := har j; positivity),
        ← Finset.mul_sum, hsr]
    have e2 : ∑ j : Fin a.length, |2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ)| =
        2 * (a.sum : ℝ) * a.sum - a.sum := by
      rw [Finset.sum_congr rfl fun j _ => abs_of_nonneg (by nlinarith [har j]),
        Finset.sum_sub_distrib, ← Finset.mul_sum, hsr]
    rw [e1, e2] at h
    linarith
  constructor
  · rintro ⟨y, hy, hcf⟩
    have hball : |y 0| + ∑ i : Fin a.length, |y i.succ| ≤ (a.sum : ℝ) * a.sum := by
      rw [← hell, ← norm_eq a y]
      exact hy
    have hky : l1Dist y (toVec (a.length + 1) (gvec k a)) ≤
        l1Dist y (toVec (a.length + 1) (hvec k a)) := by
      rw [← knn_red a hk hA y hball]
      by_contra h
      exact hcf ⟨fun h' => absurd h' hx0, fun h' => absurd h' h⟩
    rw [dist_g, dist_h] at hky
    exact partition_of_point a hA y hball (by linarith)
  · rintro ⟨t, ht⟩
    have htR : 2 * ((∑ i, if t i then a.getD i 0 else 0 : ℕ) : ℝ) = (a.sum : ℝ) := by
      exact_mod_cast ht
    let y : Fin (a.length + 1) → ℝ :=
      Fin.cons 0 (fun j => if t j then 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) else 0)
    have hball : |y 0| + ∑ i : Fin a.length, |y i.succ| ≤ (a.sum : ℝ) * a.sum := by
      simp only [y, Fin.cons_zero, Fin.cons_succ, abs_zero, zero_add]
      rw [sum_abs_choice]
      nlinarith
    refine ⟨y, ?_, ?_⟩
    · show l1Dist (toVec (a.length + 1) ((0 : ℚ) :: a.map (fun _ => (0 : ℚ)))) y ≤ _
      rw [norm_eq, hell]
      exact hball
    · have hky : l1Dist y (toVec (a.length + 1) (gvec k a)) ≤
          l1Dist y (toVec (a.length + 1) (hvec k a)) := by
        rw [dist_g, dist_h]
        simp only [y, Fin.cons_zero, Fin.cons_succ]
        have hc : ∀ j : Fin a.length,
            |(if t j then 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) else 0) -
                2 * (a.sum : ℝ) * (a.getD j 0 : ℝ)| +
              (if t j then (a.getD j 0 : ℝ) else -(a.getD j 0 : ℝ)) =
            |(if t j then 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) else 0) -
                (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ))| := by
          intro j
          have h1 : 0 ≤ 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ) := by
            nlinarith [har j]
          split_ifs
          · rw [sub_self, abs_zero, show 2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) -
              (2 * (a.sum : ℝ) * (a.getD j 0 : ℝ) - (a.getD j 0 : ℝ)) = (a.getD j 0 : ℝ) by ring,
              abs_of_nonneg (har j)]
            ring
          · rw [zero_sub, abs_neg, zero_sub, abs_neg, abs_of_nonneg h1,
              abs_of_nonneg (by nlinarith [har j])]
            ring
        have hs := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hc j
        rw [Finset.sum_add_distrib, sum_ite_getD a t, htR, sub_self, add_zero] at hs
        rw [hs]
      have := (knn_red a hk hA y hball).2 hky
      intro hiff
      exact hx0 (hiff.2 this)

theorem red_isYes_iff (hk : Odd k) (hA : 0 < a.sum) :
    IsYes ⟨k, hk⟩ (red k a) ↔ a ∈ Partition := by
  rw [mem_Partition_iff_choice, ← core_iff a hk hA]
  have hdim : (red k a).dim = a.length + 1 := by simp [red, ofData, redData, Instance.dim]
  unfold IsYes
  simp only [red_wf a hk hA, true_and]
  change (∃ y : Fin (red k a).dim → ℝ, l1Dist (toVec (red k a).dim (redData k a).2.2.1) y ≤
      ((redData k a).2.2.2 : ℝ) ∧ IsCounterfactual k (toSet (red k a).dim (redData k a).1)
        (toSet (red k a).dim (redData k a).2.1) (toVec (red k a).dim (redData k a).2.2.1) y) ↔ _
  generalize (red k a).dim = N at hdim ⊢
  subst hdim
  rfl

end Main

end Proof
