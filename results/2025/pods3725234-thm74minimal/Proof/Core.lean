import Spec

/-!
# Abstract lemmas on the `k`-NN classifier

* `gcls_pigeon`: when the positive points are exactly `m` points and `k = 2m - 1`, a
  positive classification puts all positive points in the witness set `T`, so among any `m`
  distinct negative points one lies outside `T`, hence at least as far as every positive point.
* `dist_sub`: the difference of the distances from `z` to two points is a sum over any set of
  coordinates outside of which the two points agree.
-/

namespace KMSR

open FirstOrder Language Structure DescriptiveComplexity Spec

section Pigeon

variable {P V : Type} [Finite P]

theorem gcls_pigeon (m : ℕ) (hm : 1 ≤ m) (isPos : P → Prop) (d : V → P → ℕ) (z : V)
    (fp : Fin m → P) (hfp : Function.Injective fp) (hpos : ∀ p, isPos p ↔ ∃ h, fp h = p)
    (hcls : GCls (2 * m - 1) isPos d z)
    (g : Fin m → P) (hg : Function.Injective g) (hgn : ∀ i, ¬ isPos (g i)) :
    ∃ i, ∀ h, d z (fp h) ≤ d z (g i) := by
  classical
  obtain ⟨T, hcard, hmaj, hnear⟩ := hcls
  have hrange : {p | isPos p} = Set.range fp := by
    ext p
    simp [hpos p]
  have hrc : (Set.range fp).ncard = m := by
    rw [Set.ncard_range_of_injective hfp, Nat.card_fin]
  have hTpos : T ∩ {p | isPos p} = Set.range fp := by
    rw [hrange]
    refine Set.eq_of_subset_of_ncard_le Set.inter_subset_right ?_ (Set.toFinite _)
    rw [hrange] at hmaj
    omega
  have hfpT : ∀ h, fp h ∈ T := by
    intro h
    have : fp h ∈ T ∩ {p | isPos p} := by
      rw [hTpos]
      exact ⟨h, rfl⟩
    exact this.1
  by_contra hne
  push Not at hne
  have hgT : ∀ i, g i ∈ T := by
    intro i
    by_contra hgi
    obtain ⟨h, hh⟩ := hne i
    exact absurd (hnear _ (hfpT h) _ hgi) (not_le.mpr hh)
  -- `T` contains `range fp` and `range g`, disjoint, of total size `2m > 2m - 1`.
  have hdisj : Disjoint (Set.range fp) (Set.range g) := by
    rw [Set.disjoint_left]
    rintro _ ⟨h, rfl⟩ ⟨i, hi⟩
    exact hgn i (hi ▸ (hpos _).mpr ⟨h, rfl⟩)
  have hsub : Set.range fp ∪ Set.range g ⊆ T := by
    rintro _ (⟨h, rfl⟩ | ⟨i, rfl⟩)
    · exact hfpT h
    · exact hgT i
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite T)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hrc,
    Set.ncard_range_of_injective hg, Nat.card_fin, hcard] at h1
  omega

end Pigeon

section Dist

variable {M : Type} [Language.kmsr.Structure M] [Fintype M]

/-- The contribution of a coordinate to a distance, as an integer. -/
noncomputable def ind (z : M → Prop) (p c : M) : ℤ :=
  by classical exact if MSDim c ∧ ¬(z c ↔ MSBit p c) then 1 else 0

theorem dist_eq_sum (z : M → Prop) (p : M) :
    (Spec.dist z p : ℤ) = ∑ c, ind z p c := by
  classical
  unfold Spec.dist ind
  have hs : {c | MSDim c ∧ ¬(z c ↔ MSBit p c)} =
      ((Finset.univ.filter fun c => MSDim c ∧ ¬(z c ↔ MSBit p c) : Finset M) : Set M) := by
    ext c
    simp
  rw [hs, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  rfl

theorem dist_sub (z : M → Prop) (p q : M) (S : Finset M)
    (h : ∀ c, c ∉ S → MSDim c → (MSBit p c ↔ MSBit q c)) :
    (Spec.dist z p : ℤ) - Spec.dist z q = ∑ c ∈ S, (ind z p c - ind z q c) := by
  classical
  rw [dist_eq_sum, dist_eq_sum, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) ?_
  intro c _ hc
  unfold ind
  by_cases hd : MSDim c
  · have := h c hc hd
    simp [hd, this]
  · simp [hd]

end Dist

end KMSR
