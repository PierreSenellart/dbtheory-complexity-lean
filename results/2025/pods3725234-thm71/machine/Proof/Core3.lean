import Proof.Core2

namespace Proof

open Finset Problem

/-- A counterfactual explanation within distance `nV + 1` gives a vertex cover. -/
theorem cover_of_fy (p : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 ∈ vs) (y : List Bool) (hyl : y.length = dim p vs.length)
    (hd : zc (dim p vs.length) y ≤ vs.length + 1)
    (hfy : ¬ classifiesPositive (2 * p + 1) (SpOf p vs es) (SmOf p vs.length) y) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ vs) ∧ (∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) ∧
      S.card + 1 ≤ zc (dim p vs.length) y := by
  have hN := dim_eq p vs.length
  have hM := blockM_eq p vs.length
  rw [classifiesPositive_iff _ _ _ _ (card_union_ge p vs es)] at hfy
  push Not at hfy
  have hr := hfy (dim p vs.length - 1 - zc (dim p vs.length) y)
  have hB : ((SmOf p vs.length \ SpOf p vs es).filter fun v =>
      hamming y v < dim p vs.length - 1 - zc (dim p vs.length) y) = ∅ := by
    rw [filter_eq_empty_iff]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_SmOf.1 (mem_sdiff.1 hv).1
    have h := (dist_neg p vs y hyl j hj).1
    omega
  rw [hB, card_empty] at hr
  have hA : ((SpOf p vs es).filter fun v =>
      hamming y v ≤ dim p vs.length - 1 - zc (dim p vs.length) y).card ≤ p := by
    by_contra h; have := hr (by omega); omega
  have hD : Dset p vs.length ⊆ (SpOf p vs es).filter fun v =>
      hamming y v ≤ dim p vs.length - 1 - zc (dim p vs.length) y := by
    intro v hv
    rw [mem_filter]
    refine ⟨insert_fvec_subset p vs es (mem_insert_of_mem hv), ?_⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    have h := dist_dummy p vs y hyl t (mem_range.1 ht)
    omega
  -- any other positive point is far
  have hfar : ∀ v ∈ SpOf p vs es, v ∉ Dset p vs.length →
      dim p vs.length - 1 - zc (dim p vs.length) y < hamming y v := by
    intro v hv hvD
    by_contra hle
    push Not at hle
    have hsub : insert v (Dset p vs.length) ⊆ (SpOf p vs es).filter fun v =>
        hamming y v ≤ dim p vs.length - 1 - zc (dim p vs.length) y := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact mem_filter.2 ⟨hv, hle⟩
      · exact hD hw
    have := card_le_card hsub
    rw [card_insert_of_notMem hvD, card_Dset] at this
    omega
  -- the forced edge is hit
  have hbF : 1 ≤ both (dim p vs.length) (forcedP vs.length) y := by
    have h1 := hfar _ (insert_fvec_subset p vs es (mem_insert_self _ _))
      (fvec_not_mem_Dset _ _)
    have h2 := dist_forced p vs y hyl
    omega
  -- every edge is hit
  have hbE : ∀ e ∈ es, 1 ≤ both (dim p vs.length) (edgeP vs e.1 e.2) y := by
    intro e he
    have h1 := hfar _ (mem_SpOf.2 (Or.inl ⟨e, he, rfl⟩)) (evec_not_mem_Dset p vs e (hes e he))
    have h2 := dist_edge p vs y hyl e
    have h3 := cnt_edge_pos vs e.1 e.2 (dim p vs.length) (hes e he) (by omega)
    omega
  set W := (range (dim p vs.length)).filter
    (fun i => decide (i < vs.length) = true ∧ y.getD i false = false) with hW
  refine ⟨W.image fun i => vs.getD i 0, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    simp only [hW, mem_filter, decide_eq_true_eq] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.2.1, Option.getD_some]
    exact List.getElem_mem _
  · intro e he
    obtain ⟨i, hi, hP, hy⟩ := exists_of_both_pos (hbE e he)
    simp only [edgeP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hP
    have hiW : i ∈ W := by
      simp only [hW, mem_filter, mem_range, decide_eq_true_eq]
      exact ⟨hi, hP.1, hy⟩
    rcases hP.2 with h | h
    · left; rw [← h]; exact mem_image_of_mem _ hiW
    · right; rw [← h]; exact mem_image_of_mem _ hiW
  · have h1 := card_image_le (s := W) (f := fun i => vs.getD i 0)
    have h2 := both_add_both_le (dim p vs.length) (fun i => decide (i < vs.length))
      (forcedP vs.length) y (by
        intro i h1 h2
        simp only [forcedP, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
        omega)
    have h3 : W.card = both (dim p vs.length) (fun i => decide (i < vs.length)) y := rfl
    omega

end Proof
