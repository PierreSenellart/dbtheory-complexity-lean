import Mathlib

/-! The polynomial of the independent sets of a bipartite structure. -/

namespace Proof

open Finset Polynomial

variable {α : Type} [DecidableEq α]

/-- Splitting the subsets of a disjoint union. -/
lemma sum_powerset_union {M : Type} [AddCommMonoid M] (U W : Finset α) (hUW : Disjoint U W)
    (g : Finset α → M) :
    ∑ C ∈ (U ∪ W).powerset, g C = ∑ F ∈ W.powerset, ∑ S ∈ U.powerset, g (S ∪ F) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun C => (C ∩ W, C ∩ U)) (fun p => p.2 ∪ p.1) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_product, Finset.mem_powerset] at hC ⊢
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.2 hp.1
  · intro C hC
    simp only [Finset.mem_powerset] at hC
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hx
      rcases Finset.mem_union.1 (hC hx) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨hF, hS⟩ := hp
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hw⟩
        · exact absurd hw (Finset.disjoint_left.1 hUW (hS h))
        · exact h
      · intro h; exact ⟨Or.inr h, hF h⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hu⟩
        · exact h
        · exact absurd hu (Finset.disjoint_right.1 hUW (hF h))
      · intro h; exact ⟨Or.inl h, hS h⟩
  · intro C hC
    simp only [Finset.mem_powerset] at hC
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_union.1 (hC hx) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1

/-- The polynomial of the independent sets: `∑_{C ⊆ U ∪ W, ¬φ C} (1-X)^|C| X^(|U∪W|-|C|)`,
where `φ (S ∪ F)` says that some `u ∈ S` is adjacent to some `w ∈ F`. -/
theorem indep_poly (U W : Finset α) (hUW : Disjoint U W) (adj : α → α → Prop)
    [DecidableRel adj] (φ : Finset α → Prop) [DecidablePred φ]
    (hφ : ∀ S ⊆ U, ∀ F ⊆ W, φ (S ∪ F) ↔ ∃ u ∈ S, ∃ w ∈ F, adj u w) :
    ∑ C ∈ (U ∪ W).powerset,
        (if φ C then 0 else (1 - X : ℚ[X]) ^ C.card * X ^ ((U ∪ W).card - C.card)) =
      ∑ F ∈ W.powerset, (1 - X : ℚ[X]) ^ F.card * X ^ (W.card - F.card) *
        X ^ (U.filter fun u => ∃ w ∈ F, adj u w).card := by
  rw [sum_powerset_union U W hUW]
  refine Finset.sum_congr rfl fun F hF => ?_
  rw [Finset.mem_powerset] at hF
  set N := U.filter fun u => ∃ w ∈ F, adj u w with hN
  set U' := U.filter fun u => ¬ ∃ w ∈ F, adj u w with hU'
  have hcardU : N.card + U'.card = U.card := Finset.card_filter_add_card_filter_not _
  have hU'U : U' ⊆ U := Finset.filter_subset _ _
  have hsub : U'.powerset ⊆ U.powerset := Finset.powerset_mono.2 hU'U
  rw [← Finset.sum_subset hsub]
  · have key : ∀ S ∈ U'.powerset,
        (if φ (S ∪ F) then 0 else (1 - X : ℚ[X]) ^ (S ∪ F).card * X ^ ((U ∪ W).card - (S ∪ F).card)) =
          ((1 - X : ℚ[X]) ^ F.card * X ^ (W.card - F.card) * X ^ N.card) *
            ((1 - X) ^ S.card * X ^ (U'.card - S.card)) := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      have hSU : S ⊆ U := hS.trans hU'U
      have hnφ : ¬ φ (S ∪ F) := by
        rw [hφ S hSU F hF]
        rintro ⟨u, hu, w, hw, hadj⟩
        have := hS hu
        rw [hU', Finset.mem_filter] at this
        exact this.2 ⟨w, hw, hadj⟩
      rw [if_neg hnφ]
      have hdSF : Disjoint S F := Finset.disjoint_of_subset_left hSU
        (Finset.disjoint_of_subset_right hF hUW)
      rw [Finset.card_union_of_disjoint hdSF, Finset.card_union_of_disjoint hUW]
      have h1 : S.card ≤ U'.card := Finset.card_le_card hS
      have h2 : F.card ≤ W.card := Finset.card_le_card hF
      have e : U.card + W.card - (S.card + F.card) =
          (W.card - F.card) + N.card + (U'.card - S.card) := by omega
      rw [e, pow_add, pow_add, pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
    simp
  · intro S hS hS'
    rw [Finset.mem_powerset] at hS hS'
    have : φ (S ∪ F) := by
      rw [hφ S hS F hF]
      by_contra hcon
      push_neg at hcon
      apply hS'
      intro u hu
      rw [hU', Finset.mem_filter]
      refine ⟨hS hu, ?_⟩
      rintro ⟨w, hw, hadj⟩
      exact hcon u hu w hw hadj
    rw [if_pos this]

end Proof
