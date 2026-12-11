import Proof.Database
import Proof.Interp

/-!
# From Shapley values to independent sets

* `diff_eq`: the difference of the Shapley values with `j + 1` and `j` pendants is
  `∑ r, betaMat m j r * y r`, where `y r` is the number of independent sets of size `m - r`.
* `sum_y`: the sum of `y` is the number of independent sets.
* `card_indep_eq`: the number of independent sets is `∑_{X ⊆ U} 2 ^ |free X|`.
-/

open Finset ShapleyComb Problem

namespace Reduction

variable {nU nW : ℕ} {adj : ℕ → ℕ → Bool}

/-- The Shapley value of `α` with `j` pendants. -/
noncomputable def shap (nU nW : ℕ) (adj : ℕ → ℕ → Bool) (j : ℕ) : ℚ :=
  (count ⟨db nU nW j adj, alpha⟩ : ℚ) / ((db nU nW j adj).card.factorial : ℕ)

/-- The number of independent sets of size `k`. -/
noncomputable def icount (adj : ℕ → ℕ → Bool) (nU nW k : ℕ) : ℕ :=
  ((Gf nU nW).powerset.filter fun B => Indep adj nU nW B ∧ B.card = k).card

theorem sum_by_card (f : ℕ → ℚ) :
    ∑ B ∈ (Gf nU nW).powerset, f B.card * indInd adj nU nW B =
      ∑ k ∈ range (nU + nW + 1), f k * (icount adj nU nW k : ℚ) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (nU + nW + 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl (fun B hB => by rw [(mem_filter.1 hB).2]), ← mul_sum]
    congr 1
    simp only [indInd]
    rw [sum_boole, filter_filter]
    unfold icount
    congr 2
    ext B
    simp only [mem_filter]
    tauto
  · intro B hB
    have := card_le_card (mem_powerset.1 hB)
    rw [card_Gf] at this
    exact mem_range.2 (by omega)

/-- The unknowns of the interpolation: `y r` is the number of independent sets of size
`m - r`. -/
noncomputable def yvec (adj : ℕ → ℕ → Bool) (nU nW : ℕ) (r : Fin (nU + nW + 1)) : ℚ :=
  icount adj nU nW (nU + nW - r)

theorem diff_eq (j : Fin (nU + nW + 1)) :
    shap nU nW adj (j.val + 1) - shap nU nW adj j.val =
      ∑ r, betaMat (nU + nW) j r * yvec adj nU nW r := by
  unfold shap
  rw [count_div_db, count_div_db, ← sum_sub_distrib]
  have h1 : ∀ B ∈ (Gf nU nW).powerset,
      (beta B.card (nU + nW - B.card) - beta B.card (j + 1 + (nU + nW) - B.card)) *
          indInd adj nU nW B -
        (beta B.card (nU + nW - B.card) - beta B.card (j + (nU + nW) - B.card)) *
          indInd adj nU nW B =
      beta (B.card + 1) (j + (nU + nW) - B.card) * indInd adj nU nW B := by
    intro B hB
    have hc := card_le_card (mem_powerset.1 hB)
    rw [card_Gf] at hc
    rw [← beta_add B.card (j + (nU + nW) - B.card),
      show j.val + 1 + (nU + nW) - B.card = j + (nU + nW) - B.card + 1 by omega]
    ring
  rw [sum_congr rfl h1, sum_by_card (fun k => beta (k + 1) (j + (nU + nW) - k))]
  have h2 : ∑ r, betaMat (nU + nW) j r * yvec adj nU nW r =
      ∑ r ∈ range (nU + nW + 1),
        beta (nU + nW - r + 1) (r + j) * (icount adj nU nW (nU + nW - r) : ℚ) := by
    simp only [betaMat, Matrix.of_apply, yvec]
    exact Fin.sum_univ_eq_sum_range
      (fun r => beta (nU + nW - r + 1) (r + j) * (icount adj nU nW (nU + nW - r) : ℚ)) _
  rw [h2, ← sum_range_reflect]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.1 hr
  have e1 : nU + nW + 1 - 1 - r = nU + nW - r := by omega
  rw [e1, show j + (nU + nW) - (nU + nW - r) = r + j by omega,
    show nU + nW - r + 1 = nU + nW - r + 1 from rfl]

theorem sum_y : ∑ r, yvec adj nU nW r =
    (((Gf nU nW).powerset.filter fun B => Indep adj nU nW B).card : ℚ) := by
  simp only [yvec]
  rw [Fin.sum_univ_eq_sum_range (fun r => (icount adj nU nW (nU + nW - r) : ℚ))]
  have h := sum_range_reflect (fun r => (icount adj nU nW r : ℚ)) (nU + nW + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h, card_eq_sum_card_fiberwise (f := Finset.card) (t := range (nU + nW + 1))]
  · push_cast
    refine sum_congr rfl fun k _ => ?_
    unfold icount
    rw [filter_filter]
  · intro B hB
    have := card_le_card (mem_powerset.1 (mem_filter.1 hB).1)
    rw [card_Gf] at this
    exact mem_range.2 (by omega)

theorem sum_powerset_union {α β : Type*} [DecidableEq α] [AddCommMonoid β] (A C : Finset α)
    (h : Disjoint A C) (f : Finset α → β) :
    ∑ B ∈ (A ∪ C).powerset, f B = ∑ X ∈ A.powerset, ∑ Y ∈ C.powerset, f (X ∪ Y) := by
  induction C using Finset.induction_on generalizing f with
  | empty => simp
  | insert c C hc ih =>
    have hcA : c ∉ A := fun hm => disjoint_left.1 h hm (mem_insert_self c C)
    have hAC : Disjoint A C := disjoint_of_subset_right (subset_insert c C) h
    have hcAC : c ∉ A ∪ C := by simp [hcA, hc]
    rw [show A ∪ insert c C = insert c (A ∪ C) by ext; simp, sum_powerset_insert hcAC,
      ih hAC f, ih hAC (fun B => f (insert c B)), ← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    rw [sum_powerset_insert hc]
    congr 1
    refine sum_congr rfl fun Y _ => ?_
    congr 1
    ext; simp

/-- The `T`-indices free for a set `X` of `R`-indices. -/
def freeSet (adj : ℕ → ℕ → Bool) (nW : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (range nW).filter fun t => ∀ i ∈ X, adj i t = false

/-- The embedding of `U`. -/
def eU : ℕ ↪ Fact := ⟨fun i => Fact.R (cst (i + 1)), fun a b h => by
  simp only [Fact.R.injEq] at h; have := cst_injective h; omega⟩

/-- The embedding of `W`. -/
def eW : ℕ ↪ Fact := ⟨fun t => Fact.T (cst t), fun a b h => by
  simp only [Fact.T.injEq] at h; exact cst_injective h⟩

theorem Uf_eq : Uf nU = (range nU).image eU := rfl

theorem Wf_eq : Wf nW = (range nW).image eW := rfl

theorem indep_union {X Y : Finset ℕ} (hX : X ⊆ range nU) (hY : Y ⊆ range nW) :
    Indep adj nU nW (X.image eU ∪ Y.image eW) ↔ ∀ i ∈ X, ∀ t ∈ Y, adj i t = false := by
  unfold Indep
  constructor
  · intro h i hi t ht
    by_contra ha
    simp only [Bool.not_eq_false] at ha
    exact h ⟨i, mem_range.1 (hX hi), t, mem_range.1 (hY ht), ha,
      mem_union_left _ (mem_image_of_mem eU hi), mem_union_right _ (mem_image_of_mem eW ht)⟩
  · rintro h ⟨i, _, t, _, ha, hR, hT⟩
    have hR' : i ∈ X := by
      rcases mem_union.1 hR with h1 | h1
      · obtain ⟨i', hi', he⟩ := mem_image.1 h1
        rw [eU.injective he] at hi'; exact hi'
      · obtain ⟨_, _, he⟩ := mem_image.1 h1
        exact absurd he (by simp [eW])
    have hT' : t ∈ Y := by
      rcases mem_union.1 hT with h1 | h1
      · obtain ⟨_, _, he⟩ := mem_image.1 h1
        exact absurd he (by simp [eU])
      · obtain ⟨t', ht', he⟩ := mem_image.1 h1
        rw [eW.injective he] at ht'; exact ht'
    rw [h i hR' t hT'] at ha
    exact absurd ha (by simp)

/-- **The number of independent sets.** -/
theorem card_indep_eq :
    ((Gf nU nW).powerset.filter fun B => Indep adj nU nW B).card =
      ∑ X ∈ (range nU).powerset, 2 ^ (freeSet adj nW X).card := by
  rw [card_filter, Gf, sum_powerset_union _ _ disjoint_Uf_Wf, Uf_eq, Wf_eq, powerset_image,
    sum_image (fun X _ Y _ h => image_injective eU.injective h)]
  refine sum_congr rfl fun X hX => ?_
  rw [powerset_image, sum_image (fun X _ Y _ h => image_injective eW.injective h)]
  have hX' := mem_powerset.1 hX
  have h1 : ∀ Y ∈ (range nW).powerset,
      (if Indep adj nU nW (X.image eU ∪ Y.image eW) then 1 else 0) =
        if Y ⊆ freeSet adj nW X then 1 else 0 := by
    intro Y hY
    have key : Indep adj nU nW (X.image eU ∪ Y.image eW) ↔ Y ⊆ freeSet adj nW X := by
      rw [indep_union hX' (mem_powerset.1 hY)]
      constructor
      · intro h t ht
        exact mem_filter.2 ⟨mem_powerset.1 hY ht, fun i hi => h i hi t ht⟩
      · intro h i hi t ht
        exact (mem_filter.1 (h ht)).2 i hi
    by_cases hk : Y ⊆ freeSet adj nW X
    · rw [if_pos (key.2 hk), if_pos hk]
    · rw [if_neg (fun h => hk (key.1 h)), if_neg hk]
  rw [sum_congr rfl h1, sum_boole]
  have h2 : (range nW).powerset.filter (fun Y => Y ⊆ freeSet adj nW X) =
      (freeSet adj nW X).powerset := by
    ext Y
    simp only [mem_filter, mem_powerset]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h.trans (filter_subset _ _), h⟩
  rw [h2, card_powerset]
  simp

end Reduction
