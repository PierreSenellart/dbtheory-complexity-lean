import Problem

/-!
# The `k`-NN classifier on `k + 1` points

With `|S⁺| = |S⁻| = (k + 1)/2`, the set `S⁺ ∪ S⁻` has `k + 1` points when `S⁺` and `S⁻` are
disjoint, and then `f(z̄) = 1` iff some negative point is at least as far from `z̄` as every
positive point. When they are not disjoint and `|S⁺ ∪ S⁻| ≥ k`, the classifier is constantly `1`.
-/

namespace Proof

open Problem

theorem odd_two_mul_half {k : ℕ} (hk : Odd k) : 2 * ((k + 1) / 2) = k + 1 := by
  obtain ⟨j, rfl⟩ := hk
  omega

/-- When `S⁺ ∪ S⁻` has exactly `k` points, the classifier is constantly `1`. -/
theorem knnPositive_of_ncard_eq {n k : ℕ} (hk : Odd k) {P N : Set (Fin n → ℝ)}
    (hP : P.ncard = (k + 1) / 2) (hU : (P ∪ N).ncard = k) (z : Fin n → ℝ) :
    knnPositive k P N z := by
  refine ⟨P ∪ N, le_rfl, hU, ?_, ?_⟩
  · rw [Set.union_inter_cancel_left, hP, odd_two_mul_half hk]
    omega
  · intro y _ w hw
    simp at hw

/-- **The classifier on `k + 1` points.** -/
theorem knnPositive_iff {n k : ℕ} (hk : Odd k) {P N : Set (Fin n → ℝ)} (hPf : P.Finite)
    (hNf : N.Finite) (hP : P.ncard = (k + 1) / 2) (hN : N.ncard = (k + 1) / 2)
    (hdisj : Disjoint P N) (z : Fin n → ℝ) :
    knnPositive k P N z ↔ ∃ q ∈ N, ∀ p ∈ P, l1Dist z p ≤ l1Dist z q := by
  have hU : (P ∪ N).ncard = k + 1 := by
    rw [Set.ncard_union_eq hdisj hPf hNf, hP, hN, ← two_mul, odd_two_mul_half hk]
  have hUf : (P ∪ N).Finite := hPf.union hNf
  constructor
  · rintro ⟨T, hTU, hTk, hmaj, hdist⟩
    have hTP : T ∩ P = P := by
      refine Set.eq_of_subset_of_ncard_le Set.inter_subset_right ?_ hPf
      rw [hP]
      have := odd_two_mul_half hk
      omega
    have hne : T ≠ P ∪ N := by
      intro h
      rw [h, hU] at hTk
      omega
    obtain ⟨u, huU, huT⟩ : ∃ u ∈ P ∪ N, u ∉ T := by
      by_contra h
      push Not at h
      exact hne (le_antisymm hTU h)
    have huN : u ∈ N := by
      rcases huU with hu | hu
      · exact absurd (by rw [hTP]; exact hu : u ∈ T ∩ P).1 huT
      · exact hu
    refine ⟨u, huN, fun p hp => ?_⟩
    have hpT : p ∈ T := (by rw [hTP]; exact hp : p ∈ T ∩ P).1
    exact hdist p hpT u ⟨huU, huT⟩
  · rintro ⟨q, hq, hqP⟩
    obtain ⟨u, huN, humax⟩ := Set.exists_max_image N (fun v => l1Dist z v) hNf ⟨q, hq⟩
    have huP : u ∉ P := fun h => Set.disjoint_left.1 hdisj h huN
    refine ⟨(P ∪ N) \ {u}, Set.sdiff_subset, ?_, ?_, ?_⟩
    · rw [Set.ncard_sdiff_singleton_of_mem (show u ∈ P ∪ N from Or.inr huN), hU]
      rfl
    · have : ((P ∪ N) \ {u}) ∩ P = P := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · exact fun h => h.2
        · intro hv
          exact ⟨⟨Or.inl hv, fun h => huP (h ▸ hv)⟩, hv⟩
      rw [this, hP, odd_two_mul_half hk]
      omega
    · intro y hy w hw
      have hwu : w = u := by
        by_contra h
        exact hw.2 ⟨hw.1, h⟩
      subst hwu
      rcases hy.1 with hyP | hyN
      · exact (hqP y hyP).trans (humax q hq)
      · exact humax y hyN

/-! ### Lists of rational vectors as sets -/

theorem toVec_apply {n : ℕ} (v : List ℚ) (i : Fin n) :
    toVec n v i = ((v.getD i.val 0 : ℚ) : ℝ) := rfl

theorem toVec_injective {n : ℕ} {u v : List ℚ} (hu : u.length = n) (hv : v.length = n)
    (h : toVec n u = toVec n v) : u = v := by
  apply List.ext_getElem (hu.trans hv.symm)
  intro i h1 h2
  have := congrFun h (⟨i, hu ▸ h1⟩ : Fin n)
  simp only [toVec_apply, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact_mod_cast this

theorem toSet_eq {n : ℕ} (S : List (List ℚ)) :
    toSet n S = ↑((S.map (toVec n)).toFinset) := by
  ext p
  simp [toSet]

theorem toSet_finite {n : ℕ} (S : List (List ℚ)) : (toSet n S).Finite := by
  rw [toSet_eq]
  exact Finset.finite_toSet _

theorem ncard_toSet {n : ℕ} {S : List (List ℚ)} (hS : S.Nodup)
    (hlen : ∀ v ∈ S, v.length = n) : (toSet n S).ncard = S.length := by
  rw [toSet_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup, List.length_map]
  exact hS.map_on fun u hu v hv h => toVec_injective (hlen u hu) (hlen v hv) h

theorem mem_toSet {n : ℕ} {S : List (List ℚ)} {p : Fin n → ℝ} :
    p ∈ toSet n S ↔ ∃ v ∈ S, toVec n v = p := Iff.rfl

theorem disjoint_toSet {n : ℕ} {P N : List (List ℚ)} (hP : ∀ v ∈ P, v.length = n)
    (hN : ∀ v ∈ N, v.length = n) (h : ∀ v ∈ P, v ∉ N) : Disjoint (toSet n P) (toSet n N) := by
  rw [Set.disjoint_left]
  rintro p ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  have := toVec_injective (hN v hv) (hP u hu) hvu
  exact h u hu (this ▸ hv)

/-- If `S⁺` and `S⁻` share a vector, their union has at most `k` points. -/
theorem ncard_union_le_of_common {n k : ℕ} (hk : Odd k) {P N : List (List ℚ)}
    (hPn : P.Nodup) (hNn : N.Nodup) (hP : ∀ v ∈ P, v.length = n) (hN : ∀ v ∈ N, v.length = n)
    (hPl : P.length = (k + 1) / 2) (hNl : N.length = (k + 1) / 2) {v : List ℚ} (hvP : v ∈ P)
    (hvN : v ∈ N) : (toSet n P ∪ toSet n N).ncard ≤ k := by
  have h := Set.ncard_union_add_ncard_inter (toSet n P) (toSet n N) (toSet_finite P)
    (toSet_finite N)
  have hi : 0 < (toSet n P ∩ toSet n N).ncard :=
    (Set.ncard_pos ((toSet_finite P).subset Set.inter_subset_left)).2
      ⟨toVec n v, ⟨v, hvP, rfl⟩, ⟨v, hvN, rfl⟩⟩
  rw [ncard_toSet hPn hP, ncard_toSet hNn hN, hPl, hNl, ← two_mul, odd_two_mul_half hk] at h
  omega

end Proof
