import Mathlib

/-!
# Sorting duplicate-free lists of bit strings by rank

`sortWords L` lists, for `k = 0, 1, …, |L| - 1`, the elements of `L` with exactly `k` elements of
`L` strictly below them. For a duplicate-free `L` this is the sorted list of its elements
(`sortWords_eq_sort`). It is written with list traversals only, so that it is easily certified
polynomial-time.
-/

namespace Proof

/-- The number of elements of `L` strictly below `x` (lexicographic order on `List Bool`). -/
def rank (L : List (List Bool)) (x : List Bool) : ℕ := L.countP fun y => !decide (x ≤ y)

/-- Sorting by rank. -/
def sortWords (L : List (List Bool)) : List (List Bool) :=
  (List.range L.length).flatMap fun k => L.filter fun x => rank L x == k

theorem countP_lt_countP {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true)
    {a : α} (ha : a ∈ l) (hpa : p a = false) (hqa : q a = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hl : ∀ x ∈ l, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hmono := List.countP_mono_left hl
    simp only [List.countP_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [hpa, hqa]; omega
    · have := ih hl ha
      have hb := h b (List.mem_cons_self ..)
      cases hp : p b <;> cases hq : q b <;> simp_all

theorem rank_eq (L : List (List Bool)) (x : List Bool) :
    rank L x = L.countP fun y => decide (y < x) := by
  unfold rank
  congr 1
  funext y
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_le]

theorem rank_le_of_le (L : List (List Bool)) {x y : List Bool} (h : x ≤ y) :
    rank L x ≤ rank L y := by
  rw [rank_eq, rank_eq]
  apply List.countP_mono_left
  intro z _ hz
  simp only [decide_eq_true_eq] at hz ⊢
  exact lt_of_lt_of_le hz h

theorem rank_lt_of_lt (L : List (List Bool)) {x y : List Bool} (hx : x ∈ L) (h : x < y) :
    rank L x < rank L y := by
  rw [rank_eq, rank_eq]
  refine countP_lt_countP (a := x) ?_ hx (by simp) (by simpa using h)
  intro z _ hz
  simp only [decide_eq_true_eq] at hz ⊢
  exact lt_trans hz h

theorem rank_lt_length (L : List (List Bool)) {x : List Bool} (hx : x ∈ L) :
    rank L x < L.length := by
  rw [rank_eq]
  exact List.countP_lt_length_iff.2 ⟨x, hx, by simp⟩

theorem mem_sortWords (L : List (List Bool)) (x : List Bool) :
    x ∈ sortWords L ↔ x ∈ L := by
  unfold sortWords
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨_, _, hx, _⟩; exact hx
  · intro hx; exact ⟨_, rank_lt_length L hx, hx, rfl⟩

theorem pairwise_sortWords (L : List (List Bool)) (hL : L.Nodup) :
    (sortWords L).Pairwise (· < ·) := by
  unfold sortWords
  rw [List.pairwise_flatMap]
  constructor
  · intro k _
    refine List.Pairwise.imp_of_mem ?_ (hL.filter _)
    intro a b ha hb hab
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    exfalso
    rcases lt_trichotomy a b with h | h | h
    · have := rank_lt_of_lt L ha.1 h; omega
    · exact hab h
    · have := rank_lt_of_lt L hb.1 h; omega
  · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro k k' _ _ hkk' x hx y hy
    simp only [List.mem_filter, beq_iff_eq] at hx hy
    by_contra hxy
    have := rank_le_of_le L (le_of_not_gt hxy)
    omega

/-- **Sorting by rank** sorts a duplicate-free list. -/
theorem sortWords_eq_sort (L : List (List Bool)) (hL : L.Nodup) :
    sortWords L = L.toFinset.sort (· ≤ ·) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (pairwise_sortWords L hL)
    (Finset.sortedLT_sort _).pairwise
  intro x
  rw [mem_sortWords, Finset.mem_sort, List.mem_toFinset]

end Proof
