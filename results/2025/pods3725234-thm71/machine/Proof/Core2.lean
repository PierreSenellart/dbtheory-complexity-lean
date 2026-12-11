import Proof.Core

namespace Proof

open Finset Problem

section

variable (p : ℕ) (vs : List ℕ) (y : List Bool)

theorem dist_neg (hy : y.length = dim p vs.length) (j : ℕ) (hj : j < p + 1) :
    dim p vs.length ≤ hamming y (nvec p vs.length j) + 1 + zc (dim p vs.length) y ∧
    (y.getD (vs.length + 2 + blockM p vs.length + j) false = true →
      hamming y (nvec p vs.length j) + 1 + zc (dim p vs.length) y = dim p vs.length) := by
  have h := hamming_ind _ (negP vs.length (blockM p vs.length) j) y hy
  have hc := cnt_neg vs.length (blockM p vs.length) j (dim p vs.length) (by rw [dim_eq]; omega)
  have hb := both_le_cnt (dim p vs.length) (negP vs.length (blockM p vs.length) j) y
  rw [hc] at h hb
  unfold nvec
  refine ⟨by omega, fun hyc => ?_⟩
  have : both (dim p vs.length) (negP vs.length (blockM p vs.length) j) y = 0 := by
    apply both_eq_zero_of
    intro i _ hi
    simp only [negP, decide_eq_true_eq] at hi
    rw [hi]; exact hyc
  omega

theorem dist_forced (hy : y.length = dim p vs.length) :
    hamming y (fvec p vs.length) + 2 + zc (dim p vs.length) y =
      dim p vs.length + 2 * both (dim p vs.length) (forcedP vs.length) y := by
  have h := hamming_ind _ (forcedP vs.length) y hy
  rw [cnt_forced _ _ (by rw [dim_eq]; omega)] at h
  exact h

theorem dist_dummy (hy : y.length = dim p vs.length) (t : ℕ) (ht : t < p) :
    hamming y (dvec p vs.length t) + blockM p vs.length ≤
      dim p vs.length + zc (dim p vs.length) y + 1 := by
  have h := hamming_ind _ (dummyP vs.length (blockM p vs.length) t) y hy
  have hc := cnt_dummy vs.length (blockM p vs.length) t (dim p vs.length)
    (by rw [blockM_eq]; omega) (by rw [dim_eq]; omega)
  have hb := both_le_zc (dim p vs.length) (dummyP vs.length (blockM p vs.length) t) y
  unfold dvec
  omega

theorem dist_edge (hy : y.length = dim p vs.length) (e : ℕ × ℕ) :
    hamming y (evec p vs e) + cnt (dim p vs.length) (edgeP vs e.1 e.2) + zc (dim p vs.length) y =
      dim p vs.length + 2 * both (dim p vs.length) (edgeP vs e.1 e.2) y :=
  hamming_ind _ _ y hy

end

theorem zc_replicate (N : ℕ) : zc N (List.replicate N true) = 0 := by
  rw [replicate_eq_ind, zc_ind]
  unfold cnt
  simp

theorem getD_replicate_true {N i : ℕ} (hi : i < N) : (List.replicate N true).getD i false = true := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- `f(x̄) = 1`. -/
theorem fx_pos (p : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) :
    classifiesPositive (2 * p + 1) (SpOf p vs es) (SmOf p vs.length)
      (List.replicate (dim p vs.length) true) := by
  have hxl : (List.replicate (dim p vs.length) true).length = dim p vs.length :=
    List.length_replicate
  have hz := zc_replicate (dim p vs.length)
  have hN := dim_eq p vs.length
  have hM := blockM_eq p vs.length
  rw [classifiesPositive_iff _ _ _ _ (card_union_ge p vs es)]
  refine ⟨dim p vs.length - 1, ?_, ?_⟩
  · have hsub : insert (fvec p vs.length) (Dset p vs.length) ⊆
        (SpOf p vs es).filter fun v =>
          hamming (List.replicate (dim p vs.length) true) v ≤ dim p vs.length - 1 := by
      intro v hv
      rw [mem_filter]
      refine ⟨insert_fvec_subset p vs es hv, ?_⟩
      rcases mem_insert.1 hv with rfl | hv
      · have h := dist_forced p vs _ hxl
        have hb : both (dim p vs.length) (forcedP vs.length)
            (List.replicate (dim p vs.length) true) = 0 :=
          both_eq_zero_of fun i hi _ => getD_replicate_true hi
        omega
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
        have h := dist_dummy p vs _ hxl t (mem_range.1 ht)
        omega
    have := card_le_card hsub
    rw [card_insert_of_notMem (fvec_not_mem_Dset _ _), card_Dset] at this
    exact this
  · have : ((SmOf p vs.length \ SpOf p vs es).filter fun v =>
        hamming (List.replicate (dim p vs.length) true) v < dim p vs.length - 1) = ∅ := by
      rw [filter_eq_empty_iff]
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_SmOf.1 (mem_sdiff.1 hv).1
      have h := (dist_neg p vs _ hxl j hj).2 (getD_replicate_true (by omega))
      omega
    rw [this, card_empty]; exact Nat.zero_le _

theorem edgeP_idxOf' (vs : List ℕ) (u v : ℕ) (hv : v ∈ vs) :
    edgeP vs u v (vs.idxOf v) = true := by
  unfold edgeP
  have hlt := List.idxOf_lt_length_of_mem hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨hlt, Or.inr ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_idxOf]

theorem getD_idxOf (vs : List ℕ) (v : ℕ) (hv : v ∈ vs) : vs.getD (vs.idxOf v) 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hv),
    Option.getD_some, List.getElem_idxOf]

/-- The candidate built from a vertex set `S`: flip the coordinates of `S` and the first
coordinate of the forced edge. -/
def yOf (p : ℕ) (vs : List ℕ) (S : Finset ℕ) : List Bool :=
  ind (dim p vs.length) fun i => !(decide (i < vs.length ∧ vs.getD i 0 ∈ S) || decide (i = vs.length))

theorem zc_yOf (p : ℕ) (vs : List ℕ) (hvs : vs.Nodup) (S : Finset ℕ) :
    zc (dim p vs.length) (yOf p vs S) ≤ S.card + 1 := by
  unfold yOf
  rw [zc_ind]
  unfold cnt
  simp only [Bool.not_not]
  have hsub : ((range (dim p vs.length)).filter fun i =>
      (decide (i < vs.length ∧ vs.getD i 0 ∈ S) || decide (i = vs.length)) = true) ⊆
      insert vs.length ((range vs.length).filter fun i => vs.getD i 0 ∈ S) := by
    intro i hi
    simp only [mem_filter, mem_range, Bool.or_eq_true, decide_eq_true_eq] at hi
    simp only [mem_insert, mem_filter, mem_range]
    tauto
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1))
  apply card_le_card_of_injOn (fun i => vs.getD i 0)
  · intro i hi
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi
    exact hi.2
  · intro i hi j hj hij
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1,
      List.getElem?_eq_getElem hj.1, Option.getD_some] at hij
    exact (hvs.getElem_inj_iff).1 hij

theorem getD_yOf (p : ℕ) (vs : List ℕ) (S : Finset ℕ) (i : ℕ) :
    (yOf p vs S).getD i false = (decide (i < dim p vs.length) &&
      !(decide (i < vs.length ∧ vs.getD i 0 ∈ S) || decide (i = vs.length))) :=
  getD_ind _ _ i

/-- A vertex cover gives a counterfactual explanation. -/
theorem fy_of_cover (p : ℕ) (vs : List ℕ) (hvs : vs.Nodup) (es : List (ℕ × ℕ)) (S : Finset ℕ)
    (hcov : ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) (hS : ∀ v ∈ S, v ∈ vs) :
    ¬ classifiesPositive (2 * p + 1) (SpOf p vs es) (SmOf p vs.length) (yOf p vs S) := by
  have hyl : (yOf p vs S).length = dim p vs.length := length_ind _ _
  have hN := dim_eq p vs.length
  have hM := blockM_eq p vs.length
  rw [classifiesPositive_iff _ _ _ _ (card_union_ge p vs es)]
  rintro ⟨r, hA, hB⟩
  -- the radius is below the distance of the negative points
  have hr : r + 1 + zc (dim p vs.length) (yOf p vs S) ≤ dim p vs.length := by
    by_contra hcon
    have : (SmOf p vs.length \ SpOf p vs es).filter (fun v => hamming (yOf p vs S) v < r) =
        SmOf p vs.length := by
      rw [sdiff_eq_self_of_disjoint (disjoint_SpOf_SmOf p vs es).symm, filter_eq_self]
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_SmOf.1 hv
      have h := (dist_neg p vs _ hyl j hj).2 (by
        rw [getD_yOf]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
          decide_eq_false_iff_not, not_and]
        omega)
      omega
    rw [this, card_SmOf] at hB
    omega
  have hsub : (SpOf p vs es).filter (fun v => hamming (yOf p vs S) v ≤ r) ⊆
      Dset p vs.length := by
    intro v hv
    rw [mem_filter] at hv
    obtain ⟨hv, hvr⟩ := hv
    rcases mem_SpOf.1 hv with ⟨e, he, rfl⟩ | rfl | h
    · exfalso
      have h := dist_edge p vs _ hyl e
      have hc := cnt_edge_le vs hvs e.1 e.2 (dim p vs.length)
      have hb : 1 ≤ both (dim p vs.length) (edgeP vs e.1 e.2) (yOf p vs S) := by
        rcases hcov e he with h1 | h2
        · have hlt := List.idxOf_lt_length_of_mem (hS _ h1)
          refine both_pos_of _ _ _ (vs.idxOf e.1) (by omega) (edgeP_idxOf vs _ _ (hS _ h1)) ?_
          rw [getD_yOf, getD_idxOf vs _ (hS _ h1)]
          simp only [hlt, h1, and_self, decide_true, Bool.true_or, Bool.not_true, Bool.and_false]
        · have hlt := List.idxOf_lt_length_of_mem (hS _ h2)
          refine both_pos_of _ _ _ (vs.idxOf e.2) (by omega) (edgeP_idxOf' vs _ _ (hS _ h2)) ?_
          rw [getD_yOf, getD_idxOf vs _ (hS _ h2)]
          simp only [hlt, h2, and_self, decide_true, Bool.true_or, Bool.not_true, Bool.and_false]
      omega
    · exfalso
      have h := dist_forced p vs _ hyl
      have hb : 1 ≤ both (dim p vs.length) (forcedP vs.length) (yOf p vs S) := by
        refine both_pos_of _ _ _ vs.length (by omega) (by simp [forcedP]) ?_
        rw [getD_yOf]
        simp
      omega
    · exact h
  have := (card_le_card hsub).trans_eq (card_Dset p vs.length)
  omega

end Proof
