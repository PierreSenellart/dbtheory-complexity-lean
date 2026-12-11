import Proof.RedDef

/-!
# Hamming distances to indicator vectors
-/

namespace Proof

open Finset

theorem length_ind (N : ℕ) (P : ℕ → Bool) : (ind N P).length = N := by
  simp [ind]

theorem getD_ind (N : ℕ) (P : ℕ → Bool) (i : ℕ) :
    (ind N P).getD i false = (decide (i < N) && P i) := by
  unfold ind
  by_cases h : i < N
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem ind_eq_ind {N : ℕ} {P Q : ℕ → Bool} (h : ind N P = ind N Q) {i : ℕ} (hi : i < N) :
    P i = Q i := by
  have := congrArg (fun l => l.getD i false) h
  simp only [getD_ind, hi, decide_true, Bool.true_and] at this
  exact this

/-- The Hamming distance as a sum over positions. -/
theorem hamming_eq_card (a b : List Bool) (h : a.length = b.length) :
    Problem.hamming a b =
      ((range a.length).filter fun i => a.getD i false ≠ b.getD i false).card := by
  induction a generalizing b with
  | nil => simp [Problem.hamming]
  | cons a0 a ih =>
    cases b with
    | nil => simp at h
    | cons b0 b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih' := ih b h
      unfold Problem.hamming at ih' ⊢
      rw [List.zip_cons_cons, List.filter_cons, card_filter, List.length_cons,
        sum_range_succ', ← card_filter]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih']
      by_cases h0 : a0 = b0 <;> simp [h0]

/-- Number of `true` entries of `P` below `N`. -/
def cnt (N : ℕ) (P : ℕ → Bool) : ℕ := ((range N).filter fun i => P i = true).card

/-- Number of `false` entries of `y` below `N`. -/
def zc (N : ℕ) (y : List Bool) : ℕ := ((range N).filter fun i => y.getD i false = false).card

/-- Number of positions below `N` where `P` is `true` and `y` is `false`. -/
def both (N : ℕ) (P : ℕ → Bool) (y : List Bool) : ℕ :=
  ((range N).filter fun i => P i = true ∧ y.getD i false = false).card

/-- **Distance formula**: `d(ȳ, 1_S) = N - |S| - |Z| + 2 |S ∩ Z|` where `Z` is the set of zeros
of `ȳ`. -/
theorem hamming_ind (N : ℕ) (P : ℕ → Bool) (y : List Bool) (hy : y.length = N) :
    Problem.hamming y (ind N P) + cnt N P + zc N y = N + 2 * both N P y := by
  rw [hamming_eq_card y _ (by rw [length_ind, hy]), hy]
  unfold cnt zc both
  simp only [card_filter, getD_ind]
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  have h1 : N + ∑ i ∈ range N, 2 * (if P i = true ∧ y.getD i false = false then 1 else 0) =
      ∑ i ∈ range N, (1 + 2 * (if P i = true ∧ y.getD i false = false then 1 else 0)) := by
    rw [sum_add_distrib]; simp
  rw [h1]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [hi, decide_true, Bool.true_and]
  cases P i <;> cases y.getD i false <;> simp

theorem hamming_replicate (N : ℕ) (y : List Bool) (hy : y.length = N) :
    Problem.hamming (List.replicate N true) y = zc N y := by
  rw [hamming_eq_card _ _ (by simp [hy]), List.length_replicate]
  unfold zc
  congr 1
  apply filter_congr
  intro i hi
  rw [mem_range] at hi
  simp [List.getD_eq_getElem?_getD, hi]

theorem both_le_zc (N : ℕ) (P : ℕ → Bool) (y : List Bool) : both N P y ≤ zc N y :=
  card_le_card fun i hi => by
    simp only [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2⟩

theorem replicate_eq_ind (N : ℕ) : List.replicate N true = ind N (fun _ => true) := by
  simp [ind]

theorem zc_ind (N : ℕ) (P : ℕ → Bool) : zc N (ind N P) = cnt N (fun i => !P i) := by
  unfold zc cnt
  congr 1
  apply filter_congr
  intro i hi
  rw [mem_range] at hi
  rw [getD_ind]
  simp [hi]

end Proof
