import Proof.Map

namespace NormalBoundHardness

set_option linter.unusedSectionVars false

open Problem

/-! ### Normal functions -/

/-- The index set of the sum in `IsNormal`. -/
abbrev S (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (· ≠ Finset.univ)

theorem stepFn_empty {n : ℕ} (W : Finset (Fin n)) : stepFn W ∅ = 0 := by
  simp [stepFn]

theorem stepFn_univ {n : ℕ} {W : Finset (Fin n)} (hW : W ∈ S n) : stepFn W Finset.univ = 1 := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
  simp only [stepFn, ite_eq_right_iff]
  intro h
  exact absurd (Finset.univ_subset_iff.mp h) hW

theorem stepFn_singleton {n : ℕ} (W : Finset (Fin n)) (i : Fin n) :
    stepFn W {i} = if i ∈ W then 0 else 1 := by
  simp [stepFn]

section
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {coef : Finset (Fin n) → ℝ}
  (hcoef : ∀ W, 0 ≤ coef W) (hh : ∀ X, h X = ∑ W ∈ S n, coef W * stepFn W X)
include hcoef hh

theorem h_empty : h ∅ = 0 := by
  rw [hh]; simp [stepFn_empty]

theorem h_univ : h Finset.univ = ∑ W ∈ S n, coef W := by
  rw [hh]
  exact Finset.sum_congr rfl fun W hW => by rw [stepFn_univ hW, mul_one]

theorem h_univ_sub (X : Finset (Fin n)) :
    h Finset.univ - h X = ∑ W ∈ S n, coef W * (if X ⊆ W then 1 else 0) := by
  rw [hh, hh, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [stepFn_univ hW, stepFn]
  split_ifs <;> ring

/-- A constraint `h(univ) - h(X) ≤ 0` forbids every `W ⊇ X` in the support. -/
theorem not_subset_of_zero {X : Finset (Fin n)} (hX : h Finset.univ - h X ≤ 0)
    {W : Finset (Fin n)} (hW : W ∈ S n) (hpos : 0 < coef W) : ¬ X ⊆ W := by
  intro hXW
  rw [h_univ_sub hcoef hh] at hX
  have := Finset.single_le_sum (f := fun W => coef W * (if X ⊆ W then (1:ℝ) else 0))
    (fun W _ => mul_nonneg (hcoef W) (by split_ifs <;> norm_num)) hW
  simp only [hXW, ite_true, mul_one] at this
  linarith

theorem sum_h_singleton :
    ∑ i, h {i} = ∑ W ∈ S n, coef W * (Wᶜ.card : ℝ) := by
  simp_rw [hh, stepFn_singleton]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.card_compl]
  simp [Finset.sum_ite, Finset.filter_not, Finset.card_sdiff]

end

/-! ### Reading the computed vectors -/

theorem getD_flatMap_two {α : Type*} (l : List α) (f g : α → Bool) (i : ℕ) :
    (l.flatMap fun a => [f a, g a]).getD i false =
      if h : i / 2 < l.length then (if i % 2 = 0 then f l[i / 2] else g l[i / 2]) else false := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rcases i with _ | _ | i
    · simp
    · simp
    · have h1 : (i + 2) / 2 = i / 2 + 1 := by omega
      have h2 : (i + 2) % 2 = i % 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ, ih,
        h1, h2, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

theorem length_flatMap_two {α : Type*} (l : List α) (f g : α → Bool) :
    (l.flatMap fun a => [f a, g a]).length = l.length + l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]; omega

theorem getD_append_false (l : List Bool) (i : ℕ) :
    (l ++ [false, false]).getD i false = l.getD i false := by
  rcases lt_or_ge i l.length with h | h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h,
      List.getElem?_eq_none h]
    rcases (i - l.length) with _ | _ | k <;> simp

end NormalBoundHardness
