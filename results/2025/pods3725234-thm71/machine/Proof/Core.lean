import Proof.Counts
import Proof.Classifier

/-!
# Correctness of the reduction, abstractly

`vs` is a duplicate-free list of vertices (the coordinates of the first block) and `es` a list of
edges between distinct vertices of `vs`.
-/

namespace Proof

open Finset

def evec (p : ℕ) (vs : List ℕ) (e : ℕ × ℕ) : List Bool := ind (dim p vs.length) (edgeP vs e.1 e.2)
def fvec (p nV : ℕ) : List Bool := ind (dim p nV) (forcedP nV)
def dvec (p nV t : ℕ) : List Bool := ind (dim p nV) (dummyP nV (blockM p nV) t)
def nvec (p nV j : ℕ) : List Bool := ind (dim p nV) (negP nV (blockM p nV) j)

def SpOf (p : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) : Finset (List Bool) :=
  ((es.map (evec p vs)) ++ fvec p vs.length :: (List.range p).map (dvec p vs.length)).toFinset
def SmOf (p nV : ℕ) : Finset (List Bool) := ((List.range (p + 1)).map (nvec p nV)).toFinset
def Dset (p nV : ℕ) : Finset (List Bool) := (range p).image (dvec p nV)

theorem dim_eq (p nV : ℕ) : dim p nV = nV + 2 + blockM p nV + p + 1 := rfl
theorem blockM_eq (p nV : ℕ) : blockM p nV = 2 * nV + p + 4 := rfl

theorem mem_SpOf {p : ℕ} {vs : List ℕ} {es : List (ℕ × ℕ)} {v : List Bool} :
    v ∈ SpOf p vs es ↔ (∃ e ∈ es, evec p vs e = v) ∨ v = fvec p vs.length ∨ v ∈ Dset p vs.length := by
  simp [SpOf, Dset]
  exact or_left_comm

theorem mem_SmOf {p nV : ℕ} {v : List Bool} :
    v ∈ SmOf p nV ↔ ∃ j < p + 1, nvec p nV j = v := by
  simp [SmOf]

/-! ### Distinctness -/

theorem dvec_inj {p nV t t' : ℕ} (ht : t < p) (h : dvec p nV t = dvec p nV t') : t = t' := by
  by_contra hne
  have := ind_eq_ind h (i := nV + 2 + t) (by rw [dim_eq, blockM_eq]; omega)
  simp [dummyP, blockM_eq] at this
  omega

theorem card_Dset (p nV : ℕ) : (Dset p nV).card = p := by
  rw [Dset, card_image_of_injOn fun t ht t' _ h => dvec_inj (mem_range.1 ht) h, card_range]

theorem fvec_not_mem_Dset (p nV : ℕ) : fvec p nV ∉ Dset p nV := by
  simp only [Dset, mem_image, mem_range, not_exists, not_and]
  intro t _ h
  have := ind_eq_ind h (i := nV) (by rw [dim_eq]; omega)
  simp [dummyP, forcedP] at this

theorem evec_not_mem_Dset (p : ℕ) (vs : List ℕ) (e : ℕ × ℕ) (he : e.1 ∈ vs) :
    evec p vs e ∉ Dset p vs.length := by
  simp only [Dset, mem_image, mem_range, not_exists, not_and]
  intro t _ h
  have hlt := List.idxOf_lt_length_of_mem he
  have := ind_eq_ind h (i := vs.idxOf e.1) (by rw [dim_eq]; omega)
  rw [edgeP_idxOf vs _ _ he] at this
  simp [dummyP] at this
  omega

theorem evec_ne_fvec (p : ℕ) (vs : List ℕ) (e : ℕ × ℕ) (he : e.1 ∈ vs) :
    evec p vs e ≠ fvec p vs.length := by
  intro h
  have hlt := List.idxOf_lt_length_of_mem he
  have := ind_eq_ind h (i := vs.idxOf e.1) (by rw [dim_eq]; omega)
  rw [edgeP_idxOf vs _ _ he] at this
  simp [forcedP] at this
  omega

theorem nvec_inj {p nV j j' : ℕ} (hj : j < p + 1) (h : nvec p nV j = nvec p nV j') : j = j' := by
  have := ind_eq_ind h (i := nV + 2 + blockM p nV + j) (by rw [dim_eq]; omega)
  simp [negP] at this
  exact this

theorem card_SmOf (p nV : ℕ) : (SmOf p nV).card = p + 1 := by
  rw [SmOf, List.toFinset_card_of_nodup, List.length_map, List.length_range]
  exact (List.nodup_range).map_on fun j hj j' _ h => nvec_inj (List.mem_range.1 hj) h

theorem disjoint_SpOf_SmOf (p : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) :
    Disjoint (SpOf p vs es) (SmOf p vs.length) := by
  rw [disjoint_right]
  intro v hv hv'
  obtain ⟨j, hj, rfl⟩ := mem_SmOf.1 hv
  set c := vs.length + 2 + blockM p vs.length + j
  have hc : c < dim p vs.length := by rw [dim_eq]; omega
  have hneg : negP vs.length (blockM p vs.length) j c = true := by simp [negP, c]
  rcases mem_SpOf.1 hv' with ⟨e, -, he⟩ | he | he
  · have := ind_eq_ind he hc
    rw [hneg] at this
    simp [edgeP, c] at this
    omega
  · have := ind_eq_ind he hc
    rw [hneg] at this
    simp [forcedP, c] at this
    omega
  · obtain ⟨t, -, ht⟩ := mem_image.1 he
    have := ind_eq_ind ht hc
    rw [hneg] at this
    simp [dummyP, c] at this

theorem insert_fvec_subset (p : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) :
    insert (fvec p vs.length) (Dset p vs.length) ⊆ SpOf p vs es := by
  intro v hv
  rw [mem_insert] at hv
  rw [mem_SpOf]
  rcases hv with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem card_union_ge (p : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) :
    2 * p + 1 ≤ (SpOf p vs es ∪ SmOf p vs.length).card := by
  rw [card_union_of_disjoint (disjoint_SpOf_SmOf p vs es), card_SmOf]
  have h := card_le_card (insert_fvec_subset p vs es)
  rw [card_insert_of_notMem (fvec_not_mem_Dset _ _), card_Dset] at h
  omega

end Proof
