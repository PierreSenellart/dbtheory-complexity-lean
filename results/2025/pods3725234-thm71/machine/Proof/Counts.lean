import Proof.Vectors

/-!
# Counting lemmas for the vectors of the reduction
-/

namespace Proof

open Finset

theorem both_le_cnt (N : ℕ) (P : ℕ → Bool) (y : List Bool) : both N P y ≤ cnt N P :=
  card_le_card fun i hi => by
    simp only [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩

/-- Two disjoint supports meet the zeros of `y` in disjoint sets. -/
theorem both_add_both_le (N : ℕ) (P Q : ℕ → Bool) (y : List Bool)
    (h : ∀ i, P i = true → Q i = true → False) :
    both N P y + both N Q y ≤ zc N y := by
  unfold both zc
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro i hi
    simp only [mem_union, mem_filter] at hi ⊢
    rcases hi with h' | h' <;> exact ⟨h'.1, h'.2.2⟩
  · rw [disjoint_filter]
    intro i _ h1 h2
    exact h i h1.1 h2.1

theorem cnt_single (N c : ℕ) (hc : c < N) : cnt N (fun i => decide (i = c)) = 1 := by
  unfold cnt
  rw [card_eq_one]
  refine ⟨c, ?_⟩
  ext i
  simp only [mem_filter, mem_range, decide_eq_true_eq, mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨hc, rfl⟩

theorem both_pos_of (N : ℕ) (P : ℕ → Bool) (y : List Bool) (i : ℕ) (hi : i < N)
    (hP : P i = true) (hy : y.getD i false = false) : 1 ≤ both N P y := by
  unfold both
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
  exact ⟨i, by simp only [mem_filter, mem_range]; exact ⟨hi, hP, hy⟩⟩

theorem exists_of_both_pos {N : ℕ} {P : ℕ → Bool} {y : List Bool} (h : 1 ≤ both N P y) :
    ∃ i < N, P i = true ∧ y.getD i false = false := by
  unfold both at h
  obtain ⟨i, hi⟩ := card_pos.1 h
  simp only [mem_filter, mem_range] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem both_eq_zero_of {N : ℕ} {P : ℕ → Bool} {y : List Bool}
    (h : ∀ i < N, P i = true → y.getD i false = true) : both N P y = 0 := by
  unfold both
  rw [card_eq_zero, filter_eq_empty_iff]
  intro i hi h'
  rw [mem_range] at hi
  have := h i hi h'.1
  rw [h'.2] at this
  exact Bool.false_ne_true this

/-! ### The individual vectors -/

theorem cnt_forced (nV N : ℕ) (hN : nV + 2 ≤ N) : cnt N (forcedP nV) = 2 := by
  unfold cnt forcedP
  rw [card_eq_two]
  refine ⟨nV, nV + 1, by omega, ?_⟩
  ext i
  simp only [mem_filter, mem_range, Bool.or_eq_true, decide_eq_true_eq, mem_insert,
    mem_singleton]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

theorem cnt_neg (nV M j N : ℕ) (hN : nV + 2 + M + j < N) : cnt N (negP nV M j) = 1 :=
  cnt_single N _ hN

theorem cnt_dummy (nV M t N : ℕ) (ht : t < M) (hN : nV + 2 + M ≤ N) :
    M - 1 ≤ cnt N (dummyP nV M t) := by
  unfold cnt dummyP
  have : ((Finset.Ico (nV + 2) (nV + 2 + M)).erase (nV + 2 + t)) ⊆
      (range N).filter fun i => (decide (nV + 2 ≤ i) && decide (i < nV + 2 + M) &&
        decide (i ≠ nV + 2 + t)) = true := by
    intro i hi
    simp only [mem_erase, mem_Ico] at hi
    simp only [mem_filter, mem_range, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine le_trans ?_ (card_le_card this)
  rw [card_erase_of_mem (by simp only [mem_Ico]; omega), Nat.card_Ico]
  omega

theorem cnt_edge_le (vs : List ℕ) (hvs : vs.Nodup) (u v N : ℕ) : cnt N (edgeP vs u v) ≤ 2 := by
  unfold cnt edgeP
  have : ((range N).filter fun i => (decide (i < vs.length) &&
      (decide (vs.getD i 0 = u) || decide (vs.getD i 0 = v))) = true) ⊆
      {vs.idxOf u, vs.idxOf v} := by
    intro i hi
    simp only [mem_filter, mem_range, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hi
    obtain ⟨-, hil, hiu⟩ := hi
    have hget : vs.getD i 0 = vs[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    rw [hget] at hiu
    simp only [mem_insert, mem_singleton]
    rcases hiu with h | h
    · left; rw [← h, hvs.idxOf_getElem]
    · right; rw [← h, hvs.idxOf_getElem]
  exact (card_le_card this).trans card_le_two

theorem edgeP_idxOf (vs : List ℕ) (u v : ℕ) (hu : u ∈ vs) :
    edgeP vs u v (vs.idxOf u) = true := by
  unfold edgeP
  have hlt := List.idxOf_lt_length_of_mem hu
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨hlt, Or.inl ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_idxOf]

theorem cnt_edge_pos (vs : List ℕ) (u v N : ℕ) (hu : u ∈ vs) (hN : vs.length ≤ N) :
    1 ≤ cnt N (edgeP vs u v) := by
  unfold cnt
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
  refine ⟨vs.idxOf u, ?_⟩
  simp only [mem_filter, mem_range]
  exact ⟨(List.idxOf_lt_length_of_mem hu).trans_le hN, edgeP_idxOf vs u v hu⟩

end Proof
