import Problem

/-!
# The Shapley value of an abstract game
-/

open Finset

namespace Problem

/-- The Shapley coefficient `k! (N - k - 1)! / N!`. -/
noncomputable def shapCoeff (k N : ℕ) : ℚ :=
  ((k.factorial * (N - k - 1).factorial : ℕ) : ℚ) / (N.factorial : ℚ)

/-- The Shapley value of the player `i` in the game with players `P` and utility `ν`. -/
noncomputable def shap {β : Type*} [DecidableEq β] (P : Finset β) (i : β) (ν : Finset β → ℚ) : ℚ :=
  ∑ C ∈ (P.erase i).powerset, shapCoeff C.card P.card * (ν (insert i C) - ν C)

theorem shapley_eq_shap (p : Param) (I : Instance) :
    shapley p I = shap I.endo I.fact (fun C => aggQuery p (C ∪ I.exo)) := by
  unfold shapley shap shapCoeff
  apply sum_congr rfl
  intro C _
  ring

theorem shap_image {β γ : Type*} [DecidableEq β] [DecidableEq γ] (e : β → γ) (P : Finset β)
    (i : β) (hi : i ∈ P) (he : Set.InjOn e P) (ν : Finset γ → ℚ) :
    shap (P.image e) (e i) ν = shap P i (fun C => ν (C.image e)) := by
  unfold shap
  have h1 : (P.image e).erase (e i) = (P.erase i).image e := by
    ext c
    simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun h => hne (h ▸ rfl), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hai, ha⟩, rfl⟩
      exact ⟨fun h => hai (he ha hi h), a, ha, rfl⟩
  have hinj' : Set.InjOn e (P.erase i) := he.mono (fun a ha => mem_of_mem_erase ha)
  rw [h1, card_image_of_injOn he, powerset_image, sum_image]
  · apply sum_congr rfl
    intro C hC
    rw [mem_powerset] at hC
    rw [card_image_of_injOn (hinj'.mono hC)]
    simp only [Finset.image_insert]
  · intro C₁ h₁ C₂ h₂ h
    rw [mem_coe, mem_powerset] at h₁ h₂
    exact (image_injOn_powerset_of_injOn hinj') (mem_powerset.2 h₁) (mem_powerset.2 h₂) h

theorem sum_powerset_by_card {β : Type*} [DecidableEq β] (B : Finset β) (f : Finset β → ℚ) :
    ∑ C ∈ B.powerset, f C = ∑ k ∈ range (B.card + 1), ∑ C ∈ B.powersetCard k, f C := by
  rw [← sum_fiberwise_of_maps_to (g := fun C => C.card) (t := range (B.card + 1))
    (fun C hC => by rw [mem_range]; exact Nat.lt_succ_of_le (card_le_card (mem_powerset.1 hC)))]
  apply sum_congr rfl
  intro k _
  apply sum_congr _ (fun _ _ => rfl)
  ext C
  simp only [mem_filter, mem_powerset, mem_powersetCard]

/-- **Blocking players**: if the marginal contribution of `i` vanishes on every coalition that
meets `Bl`, the Shapley value is a sum over the coalitions of `B`, grouped by size, with the
coefficients of the game with `|B| + |Bl| + 1` players. -/
theorem shap_blockers {β : Type*} [DecidableEq β] (B Bl : Finset β) (i : β)
    (hBBl : Disjoint B Bl) (hiB : i ∉ B) (hiBl : i ∉ Bl) (ν : Finset β → ℚ)
    (hkill : ∀ C ⊆ B ∪ Bl, ¬ Disjoint C Bl → ν (insert i C) - ν C = 0) :
    shap (insert i (B ∪ Bl)) i ν = ∑ k ∈ range (B.card + 1),
      shapCoeff k (B.card + Bl.card + 1) * ∑ C ∈ B.powersetCard k, (ν (insert i C) - ν C) := by
  unfold shap
  have hi : i ∉ B ∪ Bl := by simp [hiB, hiBl]
  rw [erase_insert hi, card_insert_of_notMem hi, card_union_of_disjoint hBBl]
  rw [← sum_filter_of_ne (p := fun C => Disjoint C Bl) (fun C hC hne => by
    by_contra hd
    exact hne (by rw [hkill C (mem_powerset.1 hC) hd, mul_zero]))]
  have : (B ∪ Bl).powerset.filter (fun C => Disjoint C Bl) = B.powerset := by
    ext C
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases mem_union.1 (h1 hc) with h | h
      · exact h
      · exact absurd h (disjoint_left.1 h2 hc)
    · intro h
      exact ⟨h.trans subset_union_left, disjoint_of_subset_left h hBBl⟩
  rw [this, sum_powerset_by_card]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro C hC
  rw [(mem_powersetCard.1 hC).2]

theorem shapCoeff_eq (k K d : ℕ) (hk : k ≤ K) :
    shapCoeff k (K + d + 1) = ((k.factorial : ℚ) * (K + d - k).factorial) / (K + d + 1).factorial := by
  unfold shapCoeff
  rw [show K + d + 1 - k - 1 = K + d - k by omega]
  push_cast; ring

end Problem
