import Proof.CNFInst

/-!
# From Boolean Shapley values to a signed count of covers

`∑_{r ≤ N} κ_r · BoolShapley(D_r) = ∑_{∅ ≠ A ⊆ X, A covers Y} (-1)^|A|`, where `D_r` has `r`
blocking facts, `N` is the number of the other non-distinguished endogenous facts, `X` the
`R`-vertices and `Y` the `T`-vertices (`sum_kappa_boolShapley`).
-/

namespace Problem

open Finset Cslib.Logic.PL

theorem sum_powerset_union_of_disjoint {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {s t : Finset α} (h : Disjoint s t) (F : Finset α → β) :
    ∑ C ∈ (s ∪ t).powerset, F C = ∑ A ∈ s.powerset, ∑ B ∈ t.powerset, F (A ∪ B) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun C => (C ∩ s, C ∩ t)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro C hC
    simp only [Finset.mem_powerset] at hC
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hC]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨A, B⟩ := p
    simp only at hp ⊢
    have hB : Disjoint B s := (h.mono_right hp.2).symm
    have hA : Disjoint A t := h.mono_left hp.1
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.2 hp.1, Finset.disjoint_iff_inter_eq_empty.1 hB,
      Finset.disjoint_iff_inter_eq_empty.1 hA, Finset.inter_eq_left.2 hp.2]
    simp
  · intro C hC
    simp only [Finset.mem_powerset] at hC
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hC]

section

variable {P : Param} (pt : Pattern P.query) (φ : CNF ℕ)

/-- The pivotality condition without blocking facts. -/
def piv' (C : Finset Fact) : Prop :=
  (∃ u ∈ xsOf φ, pt.Rf u ∈ C) ∧ ¬ ∃ e ∈ gEdges φ, pt.Rf e.1 ∈ C ∧ pt.Tf e.2 ∈ C

theorem card_blockSet (M : ℕ) : (blockSet pt M).card = M := by
  rw [blockSet, List.toFinset_card_of_nodup]
  · simp [fbOf]
  · refine List.Nodup.map pt.Tf_injective ?_
    refine List.Nodup.map (fun i j h => ?_) List.nodup_range
    simp only [fbv, neg_inj, Nat.cast_inj] at h
    omega

open Classical in
/-- **The Boolean Shapley value of the `r`-th database**, as a sum over coalitions of the base
facts. -/
theorem boolShapley_eq (M : ℕ) :
    P.boolShapley ((cnfInput φ M).inst pt).endo.toFinset ((cnfInput φ M).inst pt).exo.toFinset
        ((cnfInput φ M).inst pt).fact =
      ∑ C ∈ (baseSet pt φ).powerset,
        wt ((baseSet pt φ).card + M + 1) C.card * (if piv' pt φ C then 1 else 0) := by
  have hcard : ((cnfInput φ M).inst pt).endo.toFinset.card = (baseSet pt φ).card + M + 1 := by
    rw [endo_toFinset, Finset.card_insert_of_notMem (Tf_zero_not_mem_others' pt φ M),
      others'_eq, Finset.card_union_of_disjoint (disjoint_base_block pt φ M), card_blockSet]
  rw [Param.boolShapley, erase_fact, hcard]
  have hfact : ((cnfInput φ M).inst pt).fact = pt.Tf 0 := rfl
  rw [hfact]
  have hterm : ∀ C ∈ (others' pt φ M).powerset,
      wt ((baseSet pt φ).card + M + 1) C.card *
          (P.qb (insert (pt.Tf 0) C ∪ ((cnfInput φ M).inst pt).exo.toFinset) -
            P.qb (C ∪ ((cnfInput φ M).inst pt).exo.toFinset)) =
        wt ((baseSet pt φ).card + M + 1) C.card * (if piv pt φ M C then 1 else 0) := by
    intro C hC
    rw [pivot_eq pt φ M (Finset.mem_powerset.1 hC)]
  rw [Finset.sum_congr rfl hterm]
  symm
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · refine Finset.powerset_mono.2 ?_
    rw [others'_eq]; exact Finset.subset_union_left
  · intro C hC
    simp only [Finset.mem_sdiff, Finset.mem_powerset] at hC
    obtain ⟨hC1, hC2⟩ := hC
    rw [others'_eq] at hC1
    obtain ⟨F, hF, hFb⟩ := Finset.not_subset.1 hC2
    have hFbl : F ∈ blockSet pt M := by
      rcases Finset.mem_union.1 (hC1 hF) with h | h
      · exact absurd h hFb
      · exact h
    simp only [blockSet, List.mem_toFinset, List.mem_map] at hFbl
    obtain ⟨w, hw, rfl⟩ := hFbl
    have : ¬ piv pt φ M C := fun h => h.1 w hw hF
    simp [this]
  · intro C hC
    have hC' := Finset.mem_powerset.1 hC
    have hp : piv pt φ M C ↔ piv' pt φ C := by
      refine ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨fun w hw hwC => ?_, h.1, h.2⟩⟩
      have := hC' hwC
      exact Finset.disjoint_left.1 (disjoint_base_block pt φ M) this
        (List.mem_toFinset.2 (List.mem_map.2 ⟨w, hw, rfl⟩))
    simp only [hp]

open Classical in
/-- **Lagrange extrapolation applied to the Boolean Shapley values.** -/
theorem sum_kappa_boolShapley :
    ∑ r ∈ range ((baseSet pt φ).card + 1), kappa (baseSet pt φ).card r *
        P.boolShapley ((cnfInput φ r).inst pt).endo.toFinset
          ((cnfInput φ r).inst pt).exo.toFinset ((cnfInput φ r).inst pt).fact =
      ∑ C ∈ (baseSet pt φ).powerset, (if piv' pt φ C then (-1 : ℚ) ^ C.card else 0) := by
  simp_rw [boolShapley_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hk : C.card ≤ (baseSet pt φ).card := Finset.card_le_card (Finset.mem_powerset.1 hC)
  have := sum_kappa_mul_wt (baseSet pt φ).card C.card hk
  split_ifs with h
  · simp only [mul_one]
    rw [← this]
  · simp

/-- The `R`-vertices. -/
def Xset : Finset ℚ := (xsOf φ).toFinset

/-- `A` covers every `T`-vertex. -/
def Covers (A : Finset ℚ) : Prop := ∀ w ∈ ybOf φ, ∃ e ∈ gEdges φ, e.1 ∈ A ∧ e.2 = w

theorem baseSet_eq : baseSet pt φ = (Xset φ).image pt.Rf ∪ (ybOf φ).toFinset.image pt.Tf := by
  ext F
  simp [baseSet, Xset]

theorem disjoint_RT (A B : Finset ℚ) : Disjoint (A.image pt.Rf) (B.image pt.Tf) := by
  rw [Finset.disjoint_left]
  intro F hF hF'
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hF
  obtain ⟨w, -, h⟩ := Finset.mem_image.1 hF'
  exact BInput.Rf_ne_Tf P pt u w h.symm

open Classical in
theorem sum_neg_one_pow_filter {α : Type*} [DecidableEq α] (Y N : Finset α) :
    ∑ B ∈ Y.powerset, (if Disjoint B N then (-1 : ℚ) ^ B.card else 0) =
      if Y ⊆ N then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hfil : Y.powerset.filter (fun B => Disjoint B N) = (Y \ N).powerset := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  rw [hfil]
  have h := Finset.sum_powerset_neg_one_pow_card (x := Y \ N)
  have h' : ∑ m ∈ (Y \ N).powerset, (-1 : ℚ) ^ m.card =
      ((∑ m ∈ (Y \ N).powerset, (-1 : ℤ) ^ m.card : ℤ) : ℚ) := by push_cast; rfl
  rw [h', h]
  by_cases hYN : Y ⊆ N <;> simp [hYN, Finset.sdiff_eq_empty_iff_subset]

open Classical in
/-- **Signed count of covers.** -/
theorem sum_piv'_eq :
    ∑ C ∈ (baseSet pt φ).powerset, (if piv' pt φ C then (-1 : ℚ) ^ C.card else 0) =
      ∑ A ∈ (Xset φ).powerset,
        (if A.Nonempty ∧ Covers φ A then (-1 : ℚ) ^ A.card else 0) := by
  rw [baseSet_eq, sum_powerset_union_of_disjoint (disjoint_RT pt _ _), Finset.powerset_image,
    Finset.sum_image (fun A _ B _ h => Finset.image_injective pt.Rf_injective h)]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' := Finset.mem_powerset.1 hA
  rw [Finset.powerset_image, Finset.sum_image
    (fun B _ B' _ h => Finset.image_injective pt.Tf_injective h)]
  -- the neighbourhood of `A`
  set Nb : Finset ℚ := (gEdges φ).toFinset.filter (fun e => e.1 ∈ A) |>.image Prod.snd
  have hterm : ∀ B ∈ ((ybOf φ).toFinset).powerset,
      (if piv' pt φ (A.image pt.Rf ∪ B.image pt.Tf) then
          (-1 : ℚ) ^ (A.image pt.Rf ∪ B.image pt.Tf).card else 0) =
        (if A.Nonempty then (-1 : ℚ) ^ A.card else 0) *
          (if Disjoint B Nb then (-1 : ℚ) ^ B.card else 0) := by
    intro B _
    have hcard : (A.image pt.Rf ∪ B.image pt.Tf).card = A.card + B.card := by
      rw [Finset.card_union_of_disjoint (disjoint_RT pt A B),
        Finset.card_image_of_injective _ pt.Rf_injective,
        Finset.card_image_of_injective _ pt.Tf_injective]
    have hR : ∀ u, pt.Rf u ∈ A.image pt.Rf ∪ B.image pt.Tf ↔ u ∈ A := by
      intro u
      simp only [Finset.mem_union, Finset.mem_image, pt.Rf_injective.eq_iff, exists_eq_right]
      constructor
      · rintro (h | ⟨w, -, h⟩)
        · exact h
        · exact absurd h.symm (BInput.Rf_ne_Tf P pt u w)
      · exact Or.inl
    have hT : ∀ w, pt.Tf w ∈ A.image pt.Rf ∪ B.image pt.Tf ↔ w ∈ B := by
      intro w
      simp only [Finset.mem_union, Finset.mem_image, pt.Tf_injective.eq_iff, exists_eq_right]
      constructor
      · rintro (⟨u, -, h⟩ | h)
        · exact absurd h (BInput.Rf_ne_Tf P pt u w)
        · exact h
      · exact Or.inr
    have hpiv : piv' pt φ (A.image pt.Rf ∪ B.image pt.Tf) ↔ A.Nonempty ∧ Disjoint B Nb := by
      simp only [piv', hR, hT]
      refine and_congr ⟨fun ⟨u, _, hu⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ =>
        ⟨u, List.mem_toFinset.1 (hA' hu), hu⟩⟩ ?_
      rw [Finset.disjoint_right]
      constructor
      · intro h w hw hwB
        simp only [Nb, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hw
        obtain ⟨e, ⟨he, he1⟩, rfl⟩ := hw
        exact h ⟨e, he, he1, hwB⟩
      · rintro h ⟨e, he, he1, he2⟩
        exact h (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨List.mem_toFinset.2 he, he1⟩, rfl⟩)
          he2
    rw [hcard, pow_add]
    by_cases h1 : A.Nonempty <;> by_cases h2 : Disjoint B Nb <;> simp [hpiv, h1, h2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_neg_one_pow_filter]
  have hcov : (ybOf φ).toFinset ⊆ Nb ↔ Covers φ A := by
    simp only [Covers, Finset.subset_iff, List.mem_toFinset, Nb, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · intro h w hw
      obtain ⟨e, ⟨he, he1⟩, he2⟩ := h hw
      exact ⟨e, he, he1, he2⟩
    · intro h w hw
      obtain ⟨e, he, he1, he2⟩ := h w hw
      exact ⟨e, ⟨he, he1⟩, he2⟩
  by_cases h1 : A.Nonempty <;> by_cases h2 : Covers φ A <;> simp [h1, h2, hcov]

end

end Problem
