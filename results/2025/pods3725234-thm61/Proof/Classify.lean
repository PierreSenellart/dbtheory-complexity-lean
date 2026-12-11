import Spec

/-!
# The `k`-NN classifier when `|S⁺| = |S⁻| = (k + 1)/2`

With `k = 2r − 1` and `|S⁺| = |S⁻| = r`:

* if `S⁺` and `S⁻` share a vector and `|S⁺ ∪ S⁻| ≥ k`, the classifier is constantly `1`
  (`knnPos_of_overlap`);
* if they are disjoint, `f(w) = 1` iff some point of `S⁻` is at least as far from `w` as
  every point of `S⁺` (`knnPos_iff_of_disjoint`), and `f(w) = 0` iff some point of `S⁺` is
  strictly farther from `w` than every point of `S⁻` (`not_knnPos_iff_of_disjoint`).
-/

namespace CF

open Spec

variable {ι : Type}

theorem knnPos_of_overlap {k r : ℕ} (hk : k + 1 = 2 * r) {Sp Sn : Set (ι → ℝ)}
    (hfp : Sp.Finite) (hfn : Sn.Finite) (hSp : Sp.ncard = r) (hSn : Sn.ncard = r)
    (hov : (Sp ∩ Sn).Nonempty) (hk' : k ≤ (Sp ∪ Sn).ncard) (w : ι → ℝ) :
    knnPos k Sp Sn w := by
  have hi : 1 ≤ (Sp ∩ Sn).ncard := by
    rw [Nat.one_le_iff_ne_zero]
    exact (Set.ncard_pos (hfp.subset Set.inter_subset_left)).mpr hov |>.ne'
  have hu := Set.ncard_union_add_ncard_inter Sp Sn hfp hfn
  have hU : (Sp ∪ Sn).ncard = k := by omega
  refine ⟨Sp ∪ Sn, le_rfl, hU, ?_, ?_⟩
  · rw [Set.inter_eq_right.mpr Set.subset_union_left, hSp]
    omega
  · intro y _ z hz
    exact absurd hz.1 hz.2

theorem knnPos_iff_of_disjoint {k r : ℕ} (hk : k + 1 = 2 * r) {Sp Sn : Set (ι → ℝ)}
    (hfp : Sp.Finite) (hfn : Sn.Finite) (hSp : Sp.ncard = r) (hSn : Sn.ncard = r)
    (hd : Disjoint Sp Sn) (w : ι → ℝ) :
    knnPos k Sp Sn w ↔ ∃ z ∈ Sn, ∀ u ∈ Sp, dist1 w u ≤ dist1 w z := by
  have hfu : (Sp ∪ Sn).Finite := hfp.union hfn
  have hU : (Sp ∪ Sn).ncard = 2 * r := by
    rw [Set.ncard_union_eq hd hfp hfn, hSp, hSn]
    ring
  constructor
  · rintro ⟨T, hT, hTk, hmaj, hdist⟩
    have hle : (T ∩ Sp).ncard ≤ r := hSp ▸ Set.ncard_le_ncard Set.inter_subset_right hfp
    have heq : (T ∩ Sp).ncard = Sp.ncard := by omega
    have hsub : Sp ⊆ T := by
      have := Set.eq_of_subset_of_ncard_le Set.inter_subset_right heq.ge hfp
      intro u hu
      rw [← this] at hu
      exact hu.1
    have hlt : T.ncard < (Sp ∪ Sn).ncard := by omega
    obtain ⟨z, hzU, hzT⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (hfu.subset hT)
    have hzn : z ∈ Sn := by
      rcases hzU with h | h
      · exact absurd (hsub h) hzT
      · exact h
    exact ⟨z, hzn, fun u hu => hdist u (hsub hu) z ⟨hzU, hzT⟩⟩
  · rintro ⟨z0, hz0, hz0d⟩
    obtain ⟨z, hz, hzmax⟩ := Set.exists_max_image Sn (fun v => dist1 w v) hfn ⟨z0, hz0⟩
    have hzp : z ∉ Sp := fun h => Set.disjoint_left.mp hd h hz
    refine ⟨(Sp ∪ Sn) \ {z}, Set.sdiff_subset, ?_, ?_, ?_⟩
    · rw [Set.ncard_sdiff_singleton_of_mem (show z ∈ Sp ∪ Sn from Or.inr hz), hU]
      omega
    · have : ((Sp ∪ Sn) \ {z}) ∩ Sp = Sp := by
        ext u
        constructor
        · exact fun h => h.2
        · intro hu
          refine ⟨⟨Or.inl hu, ?_⟩, hu⟩
          rintro rfl
          exact hzp hu
      rw [this, hSp]
      omega
    · intro y hy z' hz'
      have hz'z : z' = z := by
        by_contra hne
        exact hz'.2 ⟨hz'.1, hne⟩
      subst hz'z
      rcases hy.1 with h | h
      · exact (hz0d y h).trans (hzmax z0 hz0)
      · exact hzmax y h

theorem not_knnPos_iff_of_disjoint {k r : ℕ} (hk : k + 1 = 2 * r) {Sp Sn : Set (ι → ℝ)}
    (hfp : Sp.Finite) (hfn : Sn.Finite) (hSp : Sp.ncard = r) (hSn : Sn.ncard = r)
    (hd : Disjoint Sp Sn) (w : ι → ℝ) :
    ¬ knnPos k Sp Sn w ↔ ∃ u ∈ Sp, ∀ z ∈ Sn, dist1 w z < dist1 w u := by
  rw [knnPos_iff_of_disjoint hk hfp hfn hSp hSn hd w]
  push Not
  constructor
  · intro h
    have hr : 0 < r := by omega
    have hne : Sp.Nonempty := by
      rw [← Set.ncard_pos hfp, hSp]
      exact hr
    obtain ⟨u, hu, humax⟩ := Set.exists_max_image Sp (fun v => dist1 w v) hfp hne
    refine ⟨u, hu, fun z hz => ?_⟩
    obtain ⟨u', hu', hlt⟩ := h z hz
    exact lt_of_lt_of_le hlt (humax u' hu')
  · rintro ⟨u, hu, hlt⟩ z hz
    exact ⟨u, hu, hlt z hz⟩

end CF
