import Problem
import Proof.Shapley
import Proof.Beta

/-!
# Facts about the problem's definitions

* `xiPdr_eq`: the wealth of a subset of `D` is `1` exactly when it contains `R(x)` and `T(y)` with
  `S(x, y) ∉ D`.
* `shapleyNumerator_eq_sum`: the permutation sum is the subset sum with weights
  `|B|! (|D| - 1 - |B|)!`.
* `count_div_eq`: `count I / |D|!` is the Beta-weighted subset sum.
-/

open Finset ShapleyComb

namespace Problem

/-- The query is satisfied by `B` in the context of `D`. -/
def Wins (D B : Finset Fact) : Prop :=
  ∃ x y, Fact.R x ∈ B ∧ Fact.T y ∈ B ∧ Fact.S x y ∉ D

noncomputable instance (D B : Finset Fact) : Decidable (Wins D B) := by
  unfold Wins; exact Classical.dec _

theorem mem_adom {D : Finset Fact} {f : Fact} (hf : f ∈ D) {c : Const} (hc : c ∈ f.consts) :
    c ∈ adom D := by
  unfold adom
  exact mem_biUnion.2 ⟨f, hf, hc⟩

theorem isPositiveSupport_iff {D B : Finset Fact} (hB : B ⊆ D) :
    IsPositiveSupport D B ↔ Wins D B := by
  unfold IsPositiveSupport satisfiesSignedQuery posWithContext Wins
  simp only [hB, true_and, mem_union, mem_image, SignedFact.pos.injEq, SignedFact.neg.injEq,
    reduceCtorEq, and_false, exists_false, or_false, false_or, exists_eq_right]
  constructor
  · rintro ⟨x, -, y, -, hR, hS, hT⟩
    refine ⟨x, y, hR, hT, ?_⟩
    unfold negPart at hS
    exact (mem_sdiff.1 hS).2
  · rintro ⟨x, y, hR, hT, hS⟩
    have hx : x ∈ adom D := mem_adom (hB hR) (by simp [Fact.consts])
    have hy : y ∈ adom D := mem_adom (hB hT) (by simp [Fact.consts])
    have hS' : Fact.S x y ∈ negPart D := by
      unfold negPart allFacts
      refine mem_sdiff.2 ⟨?_, hS⟩
      simp only [mem_union, mem_image, mem_product]
      left; right
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    refine ⟨x, ?_, y, ?_, hR, hS', hT⟩
    · unfold signedAdom
      exact mem_biUnion.2 ⟨_, mem_union_left _ (mem_image_of_mem _ hR),
        by simp [SignedFact.consts, Fact.consts]⟩
    · unfold signedAdom
      exact mem_biUnion.2 ⟨_, mem_union_left _ (mem_image_of_mem _ hT),
        by simp [SignedFact.consts, Fact.consts]⟩

theorem wins_mono {D B B' : Finset Fact} (h : B ⊆ B') (hw : Wins D B) : Wins D B' := by
  obtain ⟨x, y, hR, hT, hS⟩ := hw
  exact ⟨x, y, h hR, h hT, hS⟩

/-- The wealth function on subsets of `D`. -/
theorem xiPdr_eq {D B : Finset Fact} (hB : B ⊆ D) :
    xiPdr D B = if Wins D B then 1 else 0 := by
  unfold xiPdr
  congr 1
  apply propext
  constructor
  · rintro ⟨B', hB', hsupp⟩
    have hB'B := mem_powerset.1 hB'
    exact wins_mono hB'B ((isPositiveSupport_iff (hB'B.trans hB)).1 hsupp)
  · intro hw
    exact ⟨B, mem_powerset_self B, (isPositiveSupport_iff hB).2 hw⟩

/-- **The subset formula for the Shapley numerator.** -/
theorem shapleyNumerator_eq_sum {D : Finset Fact} {α : Fact} (hα : α ∈ D) :
    shapleyNumerator D α = ∑ B ∈ (D.erase α).powerset,
      ((B.card.factorial * (D.card - 1 - B.card).factorial : ℕ) : ℤ) *
        (xiPdr D (insert α B) - xiPdr D B) := by
  unfold shapleyNumerator
  rw [dite_cond_eq_true (eq_true hα)]
  let a : D := ⟨α, hα⟩
  let G : Finset Fact → ℤ := fun B => xiPdr D (insert α B) - xiPdr D B
  have hpred : ∀ e : D ≃ Fin D.card,
      (D.attach.filter (fun β => e β < e ⟨α, hα⟩)).map (Function.Embedding.subtype _) =
        (predSet e a).map (Function.Embedding.subtype _) := by
    intro e
    rfl
  simp only [hpred]
  rw [sum_orderings (ι := D) (n := D.card) (by simp) a (fun B => G (B.map (Function.Embedding.subtype _)))]
  refine sum_bij (fun B _ => B.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_
  · intro B hB
    rw [mem_powerset] at hB ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    have := hB hy
    rw [mem_erase] at this ⊢
    exact ⟨fun h => this.1 (Subtype.ext h), y.2⟩
  · intro B _ B' _ h
    exact map_injective _ h
  · intro B hB
    refine ⟨B.subtype (· ∈ D), ?_, ?_⟩
    · rw [mem_powerset] at hB ⊢
      intro x hx
      rw [mem_subtype] at hx
      have := hB hx
      rw [mem_erase] at this ⊢
      exact ⟨fun h => this.1 (congrArg Subtype.val h), mem_univ _⟩
    · rw [subtype_map]
      exact filter_true_of_mem fun x hx => (mem_erase.1 (mem_powerset.1 hB hx)).2
  · intro B _
    simp only [card_map, nsmul_eq_mul, G]

/-- `xiPdr` takes values `0` or `1` and is monotone on subsets of `D`. -/
theorem xiPdr_insert_sub {D B : Finset Fact} {α : Fact} (hα : α ∈ D) (hB : B ⊆ D) :
    xiPdr D (insert α B) - xiPdr D B =
      if Wins D (insert α B) ∧ ¬ Wins D B then 1 else 0 := by
  rw [xiPdr_eq hB, xiPdr_eq (insert_subset hα hB)]
  by_cases h1 : Wins D B
  · simp [h1, wins_mono (subset_insert α B) h1]
  · by_cases h2 : Wins D (insert α B) <;> simp [h1, h2]

theorem shapleyNumerator_nonneg {D : Finset Fact} {α : Fact} : 0 ≤ shapleyNumerator D α := by
  by_cases hα : α ∈ D
  · rw [shapleyNumerator_eq_sum hα]
    refine sum_nonneg fun B hB => ?_
    have hB' : B ⊆ D := (mem_powerset.1 hB).trans (erase_subset _ _)
    rw [xiPdr_insert_sub hα hB']
    positivity
  · unfold shapleyNumerator; rw [dif_neg hα]

/-- **The count divided by `|D|!`** is the Beta-weighted sum of the marginal contributions. -/
theorem count_div_eq {D : Finset Fact} {α : Fact} (hα : α ∈ D) :
    (count ⟨D, α⟩ : ℚ) / (D.card.factorial : ℕ) = ∑ B ∈ (D.erase α).powerset,
      beta B.card ((D.erase α).card - B.card) *
        (if Wins D (insert α B) ∧ ¬ Wins D B then 1 else 0) := by
  have hcount : (count ⟨D, α⟩ : ℚ) = ((shapleyNumerator D α : ℤ) : ℚ) := by
    unfold count
    simp only
    rw [show ((shapleyNumerator D α).toNat : ℚ) = (((shapleyNumerator D α).toNat : ℤ) : ℚ) by
      push_cast; rfl, Int.toNat_of_nonneg shapleyNumerator_nonneg]
  rw [hcount, shapleyNumerator_eq_sum hα]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun B hB => ?_
  have hB' : B ⊆ D := (mem_powerset.1 hB).trans (erase_subset _ _)
  have hBc : B.card < D.card := by
    have := card_le_card (mem_powerset.1 hB)
    rw [card_erase_of_mem hα] at this
    have := card_pos.2 ⟨α, hα⟩
    omega
  have hxi := xiPdr_insert_sub hα hB'
  rw [show ((xiPdr D (insert α B) : ℚ) - (xiPdr D B : ℚ)) =
      ((xiPdr D (insert α B) - xiPdr D B : ℤ) : ℚ) by push_cast; rfl, hxi]
  rw [card_erase_of_mem hα, ← weight_eq_beta hBc]
  push_cast
  split_ifs <;> simp [div_eq_mul_inv]

end Problem
