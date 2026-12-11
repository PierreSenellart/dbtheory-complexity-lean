import Mathlib

/-! A sort of bit strings by ranks, which is easy to compute in polynomial time. -/

namespace Proof

/-- `d < c` in the lexicographic order. -/
def lt' (d c : List Bool) : Bool := !decide (c ≤ d)

lemma lt'_iff {d c : List Bool} : lt' d c = true ↔ d < c := by
  simp [lt', not_le]

/-- The number of entries of `l` below `c`. -/
def rank (l : List (List Bool)) (c : List Bool) : ℕ := l.countP fun d => lt' d c

/-- The sorted list of the distinct entries of `l`. -/
def mySort (l : List (List Bool)) : List (List Bool) :=
  ((List.range l.length).filter fun i => l.any fun c => rank l c == i).map fun i =>
    (l.find? fun c => rank l c == i).getD []

lemma rank_mono (l : List (List Bool)) {c c' : List Bool} (h : c ≤ c') : rank l c ≤ rank l c' := by
  unfold rank
  refine List.countP_mono_left fun d _ hd => ?_
  rw [lt'_iff] at hd ⊢
  exact lt_of_lt_of_le hd h

lemma rank_strict (l : List (List Bool)) {c c' : List Bool} (hc : c ∈ l) (h : c < c') :
    rank l c < rank l c' := by
  unfold rank
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    simp only [List.countP_cons]
    have hmono : ∀ d, lt' d c = true → lt' d c' = true := fun d hd => by
      rw [lt'_iff] at hd ⊢; exact hd.trans h
    rcases List.mem_cons.1 hc with rfl | hc
    · have h1 : lt' c c = false := by simp [lt']
      have h2 : lt' c c' = true := lt'_iff.2 h
      have := List.countP_mono_left (l := l) (fun d _ hd => hmono d hd)
      simp [h1, h2]; omega
    · have := ih hc
      by_cases ha : lt' a c = true
      · simp [ha, hmono a ha]; omega
      · simp only [Bool.not_eq_true] at ha
        by_cases ha' : lt' a c' = true <;> simp_all <;> omega

lemma rank_lt_length (l : List (List Bool)) {c : List Bool} (hc : c ∈ l) : rank l c < l.length := by
  unfold rank
  exact List.countP_lt_length_iff.2 ⟨c, hc, by simp [lt']⟩

lemma rank_inj (l : List (List Bool)) {c c' : List Bool} (hc : c ∈ l) (hc' : c' ∈ l)
    (h : rank l c = rank l c') : c = c' := by
  rcases lt_trichotomy c c' with h' | h' | h'
  · exact absurd h (rank_strict l hc h').ne
  · exact h'
  · exact absurd h.symm (rank_strict l hc' h').ne

lemma find_rank (l : List (List Bool)) {c : List Bool} (hc : c ∈ l) :
    (l.find? fun d => rank l d == rank l c).getD [] = c := by
  obtain ⟨d, hd⟩ : ∃ d, l.find? (fun d => rank l d == rank l c) = some d := by
    rcases h : l.find? (fun d => rank l d == rank l c) with _ | d
    · exfalso
      have := List.find?_eq_none.1 h c hc
      simp at this
    · exact ⟨d, rfl⟩
  rw [hd, Option.getD_some]
  have hdm := List.mem_of_find?_eq_some hd
  have hdr := List.find?_some hd
  simp only [beq_iff_eq] at hdr
  exact rank_inj l hdm hc hdr

lemma mem_mySort (l : List (List Bool)) (c : List Bool) : c ∈ mySort l ↔ c ∈ l := by
  unfold mySort
  simp only [List.mem_map, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, ⟨-, d, hd, rfl⟩, rfl⟩
    rw [find_rank l hd]; exact hd
  · intro hc
    exact ⟨rank l c, ⟨rank_lt_length l hc, c, hc, rfl⟩, find_rank l hc⟩

lemma mySort_pairwise (l : List (List Bool)) : (mySort l).Pairwise (· < ·) := by
  unfold mySort
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ ((List.pairwise_lt_range).filter _)
  intro i j hi hj hij
  simp only [List.mem_filter, List.any_eq_true, beq_iff_eq] at hi hj
  obtain ⟨-, c, hc, rfl⟩ := hi
  obtain ⟨-, c', hc', rfl⟩ := hj
  rw [find_rank l hc, find_rank l hc']
  by_contra hle
  rw [not_lt] at hle
  exact absurd (rank_mono l hle) (not_le.2 hij)

/-- **The rank sort is `Finset.sort`.** -/
theorem mySort_eq (l : List (List Bool)) : mySort l = l.toFinset.sort (· ≤ ·) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (mySort_pairwise l) ?_ ?_
  · exact (Finset.sortedLT_sort _).pairwise
  · intro c; rw [mem_mySort, Finset.mem_sort, List.mem_toFinset]

end Proof
