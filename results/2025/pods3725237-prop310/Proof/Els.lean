import Proof.Defs

/-!
# The elements of the instance in the ambient order

The bits of an address are written in the ambient order of the instance: `els` is
the list of its elements in that order.
-/

namespace Proof

variable (A : Type) [LinearOrder A] [Fintype A] [Nonempty A]

/-- The elements, in increasing order. -/
noncomputable def els : List A := (Finset.univ : Finset A).sort (· ≤ ·)

variable {A}

theorem els_pairwise : (els A).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort (Finset.univ : Finset A) (· ≤ ·)
  have h2 := Finset.sort_nodup (Finset.univ : Finset A) (· ≤ ·)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

theorem mem_els (a : A) : a ∈ els A := by simp [els]

theorem els_length : (els A).length = Fintype.card A := by simp [els]

theorem els_pos : 0 < (els A).length := by rw [els_length]; exact Fintype.card_pos

theorem els_nodup : (els A).Nodup := Finset.sort_nodup _ _

theorem els_lt_iff {i j : ℕ} (hi : i < (els A).length) (hj : j < (els A).length) :
    (els A)[i] < (els A)[j] ↔ i < j := by
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with hc | rfl
    · exact lt_asymm h (List.pairwise_iff_getElem.1 els_pairwise j i hj hi hc)
    · exact lt_irrefl _ h
  · exact fun h => List.pairwise_iff_getElem.1 els_pairwise i j hi hj h

/-- The index of an element. -/
noncomputable def idx (a : A) : ℕ := (els A).idxOf a

theorem idx_lt (a : A) : idx a < (els A).length := List.idxOf_lt_length_of_mem (mem_els a)

@[simp] theorem els_idx (a : A) : (els A)[idx a]'(idx_lt a) = a := List.getElem_idxOf _

@[simp] theorem idx_els (i : ℕ) (hi : i < (els A).length) : idx (els A)[i] = i :=
  els_nodup.idxOf_getElem i hi

theorem idx_inj {a b : A} (h : idx a = idx b) : a = b := by
  rw [← els_idx a, ← els_idx b]; simp only [h]

theorem idx_lt_iff (a b : A) : idx a < idx b ↔ a < b := by
  rw [← els_lt_iff (idx_lt a) (idx_lt b)]; simp

theorem els_zero : (els A)[0]'els_pos = amin A := by
  apply le_antisymm
  · rw [← els_idx (amin A)]
    rcases Nat.eq_zero_or_pos (idx (amin A)) with h | h
    · simp only [h]; rfl
    · exact le_of_lt ((els_lt_iff els_pos (idx_lt _)).2 h)
  · exact Finset.min'_le _ _ (Finset.mem_univ _)

theorem els_last : (els A)[(els A).length - 1]'(by have := els_pos (A := A); omega) = amax A := by
  have hp := els_pos (A := A)
  apply le_antisymm
  · exact Finset.le_max' _ _ (Finset.mem_univ _)
  · rw [← els_idx (amax A)]
    have := idx_lt (amax A)
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt this) with h | h
    · exact le_of_lt ((els_lt_iff (idx_lt _) (by omega)).2 h)
    · simp only [h]; rfl

theorem idx_amin : idx (amin A) = 0 := by
  rw [← els_zero]; exact idx_els 0 els_pos

theorem idx_amax : idx (amax A) = (els A).length - 1 := by
  have := els_pos (A := A)
  rw [← els_last]; exact idx_els _ _

/-- Successors in the ambient order are consecutive in `els`. -/
theorem aNext_iff (p r : A) : ANext p r ↔ idx r = idx p + 1 := by
  constructor
  · rintro ⟨hlt, hno⟩
    have h1 := (idx_lt_iff p r).2 hlt
    by_contra hne
    have hlt' : idx p + 1 < idx r := by omega
    have hz : idx p + 1 < (els A).length := by have := idx_lt r; omega
    apply hno (els A)[idx p + 1]
    constructor
    · rw [← idx_lt_iff]; simp
    · rw [← idx_lt_iff]; simpa using hlt'
  · intro h
    refine ⟨(idx_lt_iff p r).1 (by omega), fun z ⟨h1, h2⟩ => ?_⟩
    rw [← idx_lt_iff] at h1 h2
    omega

theorem aNext_els (i : ℕ) (hi : i + 1 < (els A).length) :
    ANext (els A)[i] (els A)[i + 1] := by
  rw [aNext_iff, idx_els, idx_els]

theorem eq_amax_iff (a : A) : a = amax A ↔ idx a = (els A).length - 1 := by
  constructor
  · rintro rfl; exact idx_amax
  · intro h; exact idx_inj (h.trans idx_amax.symm)

theorem eq_amin_iff (a : A) : a = amin A ↔ idx a = 0 := by
  constructor
  · rintro rfl; exact idx_amin
  · intro h; exact idx_inj (h.trans idx_amin.symm)

end Proof
