import Problem

open Finset

namespace ProofCore

/-- The vector `(g 0, …, g (n-1))`. -/
def vecOf (n : ℕ) (g : ℕ → Bool) : List Bool := (List.range n).map g

@[simp] theorem length_vecOf (n : ℕ) (g : ℕ → Bool) : (vecOf n g).length = n := by
  simp [vecOf]

theorem getD_vecOf {n i : ℕ} {g : ℕ → Bool} (h : i < n) : (vecOf n g).getD i false = g i := by
  simp [vecOf, List.getD_eq_getElem?_getD, h]

theorem getD_replicate' {n i : ℕ} {b : Bool} (h : i < n) : (List.replicate n b).getD i false = b := by
  simp [List.getD_eq_getElem?_getD, h]

theorem hamming_nil : Problem.hamming [] [] = 0 := rfl

theorem hamming_cons (a b : Bool) (l m : List Bool) :
    Problem.hamming (a :: l) (b :: m) = (if a = b then 0 else 1) + Problem.hamming l m := by
  unfold Problem.hamming
  by_cases h : a = b
  · simp [h]
  · simp [h]; omega

theorem hamming_eq_sum : ∀ (a b : List Bool), a.length = b.length →
    Problem.hamming a b = ∑ i ∈ range a.length,
      (if a.getD i false = b.getD i false then 0 else 1)
  | [], [], _ => by simp [Problem.hamming]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    rw [hamming_cons, hamming_eq_sum a b (by simpa using h), List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    omega

theorem hamming_append {a b c d : List Bool} (h : a.length = c.length) :
    Problem.hamming (a ++ b) (c ++ d) = Problem.hamming a c + Problem.hamming b d := by
  unfold Problem.hamming
  rw [List.zip_append h, List.filter_append, List.length_append]

theorem hamming_comm (a b : List Bool) : Problem.hamming a b = Problem.hamming b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      rw [hamming_cons, hamming_cons, ih]
      by_cases h : x = y
      · simp [h]
      · simp [h, Ne.symm h]

/-- Number of `true` entries among the first `n`. -/
def onesN (n : ℕ) (w : List Bool) : ℕ := ∑ i ∈ range n, if w.getD i false = true then 1 else 0

/-- Number of `false` entries among the first `n`. -/
def zerosN (n : ℕ) (w : List Bool) : ℕ := ∑ i ∈ range n, if w.getD i false = true then 0 else 1

theorem onesN_add_zerosN (n : ℕ) (w : List Bool) : onesN n w + zerosN n w = n := by
  unfold onesN zerosN
  rw [← Finset.sum_add_distrib]
  have : ∀ i ∈ range n, ((if w.getD i false = true then 1 else 0) +
      (if w.getD i false = true then 0 else 1)) = 1 := by
    intro i _; split_ifs <;> rfl
  rw [Finset.sum_congr rfl this]; simp

theorem hamming_zeros {w : List Bool} {n : ℕ} (hw : w.length = n) :
    Problem.hamming w (List.replicate n false) = onesN n w := by
  rw [hamming_eq_sum _ _ (by simp [hw]), hw, onesN]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [getD_replicate' (Finset.mem_range.1 hi)]
  cases w.getD i false <;> rfl

theorem hamming_ones {w : List Bool} {n : ℕ} (hw : w.length = n) :
    Problem.hamming w (List.replicate n true) = zerosN n w := by
  rw [hamming_eq_sum _ _ (by simp [hw]), hw, zerosN]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [getD_replicate' (Finset.mem_range.1 hi)]

theorem hamming_le_length {a b : List Bool} (h : a.length = b.length) :
    Problem.hamming a b ≤ a.length := by
  unfold Problem.hamming
  refine (List.length_filter_le _ _).trans ?_
  simp [h]

/-- The edge vector with ones exactly at positions `u` and `v`. -/
def edgeVec (n u v : ℕ) : List Bool := vecOf n fun j => decide (j = u ∨ j = v)

theorem hamming_edgeVec {w : List Bool} {n u v : ℕ} (hw : w.length = n) (hu : u < n)
    (hv : v < n) (huv : u ≠ v) :
    Problem.hamming w (edgeVec n u v) + 2 * (if w.getD u false = true then 1 else 0)
      + 2 * (if w.getD v false = true then 1 else 0) = onesN n w + 2 := by
  rw [hamming_eq_sum _ _ (by simp [hw, edgeVec]), hw, onesN]
  have key : ∀ i ∈ range n,
      ((if w.getD i false = (edgeVec n u v).getD i false then 0 else 1)
        + (if i = u then 2 * (if w.getD i false = true then 1 else 0) else 0)
        + (if i = v then 2 * (if w.getD i false = true then 1 else 0) else 0))
      = ((if w.getD i false = true then 1 else 0) + (if i = u then 1 else 0)
        + (if i = v then 1 else 0)) := by
    intro i hi
    rw [edgeVec, getD_vecOf (Finset.mem_range.1 hi)]
    by_cases h1 : i = u
    · subst h1
      have : ¬ i = v := huv
      cases w.getD i false <;> simp [this]
    · by_cases h2 : i = v
      · subst h2
        cases w.getD i false <;> simp [h1]
      · cases w.getD i false <;> simp [h1, h2]
  have := Finset.sum_congr rfl key
  simp only [Finset.sum_add_distrib] at this
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq'] at this
  simp only [Finset.mem_range, hu, hv, ite_true] at this
  omega

end ProofCore
