import Proof.Beta
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination

/-!
# The interpolation system

The differences of consecutive Shapley values are `∑ r, beta (m - r + 1) (r + j) * y r`, where
`y r` is the number of independent sets of size `m - r`. The matrix
`(beta (m - r + 1) (r + j))_{j, r ≤ m}` is a diagonal rescaling of the symmetric Pascal matrix
`(C(r + j, j))`, which is invertible, so the system has a unique solution, which the library's
`ratSolve` returns.
-/

open Finset ShapleyComb Cslib.LinearAlgebra

namespace Reduction

theorem choose_add_eq_sum (r j : ℕ) :
    ((r + j).choose j : ℚ) = ∑ l ∈ range (j + 1), (j.choose l : ℚ) * (r.choose l : ℚ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hl)
  rw [Nat.choose_symm hl']
  ring

/-- **Pascal vanishing**: a vector annihilated by the symmetric Pascal matrix is zero. -/
theorem pascal_vanish (N : ℕ) (z : ℕ → ℚ)
    (h : ∀ j < N, ∑ r ∈ range N, ((r + j).choose j : ℚ) * z r = 0) : ∀ r < N, z r = 0 := by
  set w : ℕ → ℚ := fun l => ∑ r ∈ range N, (r.choose l : ℚ) * z r with hw
  have h1 : ∀ j < N, ∑ l ∈ range (j + 1), (j.choose l : ℚ) * w l = 0 := by
    intro j hj
    rw [← h j hj]
    simp only [hw, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [choose_add_eq_sum, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    ring
  have h2 : ∀ j < N, w j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have := h1 j hj
      rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at this
      rw [sum_eq_zero (fun l hl => by
        rw [ih l (mem_range.1 hl) (by have := mem_range.1 hl; omega), mul_zero])] at this
      simpa using this
  -- downward induction
  have h3 : ∀ d, ∀ r < N, N - 1 - r = d → z r = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro r hr hd
      have hwr := h2 r hr
      simp only [hw] at hwr
      rw [← hwr]
      rw [← sum_range_add_sum_Ico _ (show r + 1 ≤ N by omega), sum_range_succ]
      rw [sum_eq_zero (fun s hs => by
        rw [Nat.choose_eq_zero_of_lt (mem_range.1 hs), Nat.cast_zero, zero_mul])]
      rw [sum_eq_zero (fun s hs => by
        have hs' := mem_Ico.1 hs
        rw [ih (N - 1 - s) (by omega) s (by omega) rfl, mul_zero])]
      simp
  exact fun r hr => h3 _ r hr rfl

/-- The interpolation matrix. -/
def betaMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  Matrix.of fun j r => beta (m - r + 1) (r + j)

theorem beta_entry (m j r : ℕ) (hr : r ≤ m) :
    beta (m - r + 1) (r + j) =
      ((j.factorial : ℚ) / ((m + j + 2).factorial : ℚ)) *
        (((m - r + 1).factorial * r.factorial : ℕ) : ℚ) * ((r + j).choose j : ℚ) := by
  unfold beta
  have h1 : m - r + 1 + (r + j) + 1 = m + j + 2 := by omega
  rw [h1]
  have h2 : ((r + j).factorial : ℚ) = ((r + j).choose j : ℚ) * r.factorial * j.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial r j).symm
  push_cast
  rw [h2]
  have : ((m + j + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem betaMat_mulVec_eq_zero {m : ℕ} {x : Fin (m + 1) → ℚ} (hx : (betaMat m).mulVec x = 0) :
    x = 0 := by
  let z : ℕ → ℚ := fun r =>
    if h : r < m + 1 then (((m - r + 1).factorial * r.factorial : ℕ) : ℚ) * x ⟨r, h⟩ else 0
  have hz : ∀ j < m + 1, ∑ r ∈ range (m + 1), ((r + j).choose j : ℚ) * z r = 0 := by
    intro j hj
    have hj' := congrFun hx ⟨j, hj⟩
    simp only [Matrix.mulVec, dotProduct, betaMat, Matrix.of_apply, Pi.zero_apply] at hj'
    have hne : ((j.factorial : ℚ) / ((m + j + 2).factorial : ℚ)) ≠ 0 := by
      have := Nat.factorial_ne_zero j
      have := Nat.factorial_ne_zero (m + j + 2)
      positivity
    have : ((j.factorial : ℚ) / ((m + j + 2).factorial : ℚ)) *
        ∑ r ∈ range (m + 1), ((r + j).choose j : ℚ) * z r = 0 := by
      rw [← hj', mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun r _ => ?_
      simp only [z, r.isLt, dif_pos, Fin.eta]
      rw [beta_entry m j r (by omega)]
      ring
    exact (mul_eq_zero.1 this).resolve_left hne
  have := pascal_vanish (m + 1) z hz
  funext r
  have hr := this r r.isLt
  simp only [z, r.isLt, dif_pos, Fin.eta] at hr
  have hne : (((m - r.val + 1).factorial * r.val.factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  exact (mul_eq_zero.1 hr).resolve_left hne

theorem betaMat_mulVec_injective (m : ℕ) : Function.Injective (betaMat m).mulVec := by
  intro x y h
  have : (betaMat m).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.1 (betaMat_mulVec_eq_zero this)

/-- The rows of the interpolation matrix, as lists. -/
def betaRows (m : ℕ) : List (List ℚ) :=
  (List.range (m + 1)).map fun j => (List.range (m + 1)).map fun r => beta (m - r + 1) (r + j)

/-- The linear system of the interpolation. -/
def sysOf (m : ℕ) (rhs : List ℚ) : LinearSystemInput :=
  ⟨⟨m + 1, m + 1, betaRows m⟩, rhs⟩

theorem sysOf_toMatrix (m : ℕ) (rhs : List ℚ) :
    (sysOf m rhs).matrix.toMatrix = betaMat m := by
  ext j r
  have hj : j.val < m + 1 := j.isLt
  have hr : r.val < m + 1 := r.isLt
  show ((betaRows m).getD j.val []).getD r.val 0 = beta (m - r.val + 1) (r.val + j.val)
  simp [betaRows, List.getD_eq_getElem?_getD, hj, hr]

/-- **Solving the interpolation system.** If the right-hand side is `betaMat m` applied to `y`,
`ratSolve` returns a list whose sum is the sum of `y`. -/
theorem ratSolve_sysOf (m : ℕ) (y : Fin (m + 1) → ℚ) (rhs : List ℚ)
    (hrhs : ∀ j : Fin (m + 1), rhs.getD j 0 = ∑ r, betaMat m j r * y r) :
    ∃ x, (ratSolve (sysOf m rhs)).solution = some x ∧ x.sum = ∑ r, y r := by
  have hspec := ratSolve_spec (sysOf m rhs)
  simp only at hspec
  obtain ⟨hsome, hnone⟩ := hspec
  have hb : (sysOf m rhs).matrix.toMatrix.mulVec y = fun j => (sysOf m rhs).rhs.getD j.val 0 := by
    funext j
    rw [sysOf_toMatrix]
    simp only [sysOf]
    rw [hrhs j]
    rfl
  have hcons : (ratSolve (sysOf m rhs)).solution ≠ none := by
    intro h
    exact (hnone.1 h) ⟨y, hb⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hcons
  obtain ⟨hlen, hAx⟩ := hsome x hx
  refine ⟨x, hx, ?_⟩
  have hxy : (fun j : Fin (sysOf m rhs).matrix.numCols => x.getD j.val 0) = y := by
    apply betaMat_mulVec_injective m
    rw [← sysOf_toMatrix m rhs]
    exact hAx.trans hb.symm
  have hlen' : x.length = m + 1 := hlen
  rw [← hxy]
  change x.sum = ∑ j : Fin (m + 1), x.getD j.val 0
  rw [Fin.sum_univ_eq_sum_range (fun j => x.getD j 0), ← hlen']
  clear hxy hAx hx hlen hlen'
  induction x with
  | nil => simp
  | cons a l ih => simp [sum_range_succ', ih, add_comm]

/-- `ratSolve` returns exactly the solution vector. -/
theorem ratSolve_sysOf_eq (m : ℕ) (y : Fin (m + 1) → ℚ) (rhs : List ℚ)
    (hrhs : ∀ j : Fin (m + 1), rhs.getD j 0 = ∑ r, betaMat m j r * y r) :
    (ratSolve (sysOf m rhs)).solution = some (List.ofFn y) := by
  have hspec := ratSolve_spec (sysOf m rhs)
  simp only at hspec
  obtain ⟨hsome, hnone⟩ := hspec
  have hb : (sysOf m rhs).matrix.toMatrix.mulVec y = fun j => (sysOf m rhs).rhs.getD j.val 0 := by
    funext j
    rw [sysOf_toMatrix]
    simp only [sysOf]
    rw [hrhs j]
    rfl
  have hcons : (ratSolve (sysOf m rhs)).solution ≠ none := by
    intro h
    exact (hnone.1 h) ⟨y, hb⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hcons
  obtain ⟨hlen, hAx⟩ := hsome x hx
  rw [hx]
  congr 1
  have hxy : (fun j : Fin (sysOf m rhs).matrix.numCols => x.getD j.val 0) = y := by
    apply betaMat_mulVec_injective m
    rw [← sysOf_toMatrix m rhs]
    exact hAx.trans hb.symm
  have hlen' : x.length = m + 1 := hlen
  refine List.ext_getElem (by simp [hlen']) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  have h2' : i < (sysOf m rhs).matrix.numCols := by
    show i < m + 1
    simpa using h2
  have := congrFun hxy ⟨i, h2'⟩
  simp only at this
  rw [List.getD_eq_getElem _ _ h1] at this
  exact this

end Reduction
