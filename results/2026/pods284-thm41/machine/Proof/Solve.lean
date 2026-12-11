import Proof.Instance
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination

/-! The linear system solved by the reduction, and the correctness of its solution. -/

namespace Proof

open Polynomial Finset Cslib.LinearAlgebra Matrix

lemma coeff_one_sub_X_pow (i n : ℕ) :
    ((1 - X : ℚ[X]) ^ i).coeff n = (-1) ^ n * (i.choose n : ℚ) := by
  induction i generalizing n with
  | zero =>
    rcases n with _ | n
    · simp
    · simp [coeff_one]
  | succ i ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    rcases n with _ | n
    · simp [ih, coeff_zero_eq_eval_zero]
    · rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ']
      push_cast; ring

variable (A : List (List Bool))

/-- The number of unknowns minus one: the degree bound `2 n r + |E|`. -/
def Dval : ℕ := 2 * A.length * reps A + (elist A).length

/-- The coefficient of unknown `j` in the last equation. -/
def coefC (j : ℕ) : ℚ :=
  if 2 * A.length * reps A ≤ j then
    (-1) ^ A.length * ((j - 2 * A.length * reps A).choose A.length : ℚ) else 0

/-- The entry `(m, j)` of the matrix. -/
def matEntry (m j : ℕ) : ℚ :=
  if m ≤ Dval A then (if j ≤ Dval A then 1 / ((m + j : ℕ) + 1 : ℚ) else 0)
  else (if j ≤ Dval A then -coefC A j else 1)

/-- The linear system, with right-hand side `rhs`. -/
def sysOf (rhs : List ℚ) : LinearSystemInput :=
  ⟨⟨Dval A + 2, Dval A + 2,
    (List.range (Dval A + 2)).map fun m => (List.range (Dval A + 2)).map fun j => matEntry A m j⟩,
    rhs⟩

lemma Ppoly_natDegree : (Ppoly A (reps A)).natDegree ≤ Dval A := by
  unfold Ppoly Dval
  refine natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
  rw [mem_powerset] at hF
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_term_le F.card ((edges A).card - F.card)
  have h2 : (X ^ (reps A * (cover A F).card) : ℚ[X]).natDegree = reps A * (cover A F).card := by
    simp
  have h3 := card_cover_le A hF
  have h4 := card_le_card hF
  have h5 : reps A * (cover A F).card ≤ reps A * (2 * A.length) := Nat.mul_le_mul_left _ h3
  rw [length_elist, h2]
  have h6 : reps A * (2 * A.length) = 2 * A.length * reps A := by ring
  omega

lemma entry_sysOf (rhs : List ℚ) (i j : Fin (Dval A + 2)) :
    (sysOf A rhs).matrix.toMatrix i j = matEntry A i j := by
  simp [sysOf, RatTable.toMatrix_apply, RatTable.entry]

/-- The sum defining the number of perfect matchings in terms of the coefficients. -/
lemma sum_coefC : ∑ j ∈ range (Dval A + 1), coefC A j * (Ppoly A (reps A)).coeff j =
    (Cslib.Complexity.ZeroOnePermanent A : ℚ) := by
  rw [← extract A (reps A) (by rw [← length_elist]; unfold reps; omega)]
  have hD : Dval A + 1 = 2 * A.length * reps A + ((edges A).card + 1) := by
    unfold Dval; rw [length_elist]; ring
  rw [hD, sum_range_add]
  have h0 : ∑ j ∈ range (2 * A.length * reps A), coefC A j * (Ppoly A (reps A)).coeff j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    simp [coefC, not_le.2 hj]
  rw [h0, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_one_sub_X_pow, coefC, if_pos (by omega)]
  rw [show 2 * A.length * reps A + i - 2 * A.length * reps A = i by omega,
    show i + reps A * (2 * A.length) = 2 * A.length * reps A + i by ring]
  ring


/-- The matrix of the system. -/
def matM : Matrix (Fin (Dval A + 2)) (Fin (Dval A + 2)) ℚ := Matrix.of fun i j => matEntry A i j

lemma toMatrix_sysOf (rhs : List ℚ) :
    ((sysOf A rhs).matrix.toMatrix : Matrix (Fin (Dval A + 2)) (Fin (Dval A + 2)) ℚ) = matM A := by
  ext i j; exact entry_sysOf A rhs i j

lemma mulVec_matM (v : ℕ → ℚ) (i : Fin (Dval A + 2)) :
    (matM A *ᵥ (fun j : Fin (Dval A + 2) => v j)) i =
      ∑ j ∈ range (Dval A + 1), matEntry A i j * v j + matEntry A i (Dval A + 1) * v (Dval A + 1) := by
  simp only [Matrix.mulVec, dotProduct, matM, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => matEntry A i j * v j), sum_range_succ]

lemma row_le (i : Fin (Dval A + 2)) (hi : (i : ℕ) ≤ Dval A) (v : ℕ → ℚ) :
    (matM A *ᵥ (fun j : Fin (Dval A + 2) => v j)) i =
      ∑ j ∈ range (Dval A + 1), v j / ((i + j : ℕ) + 1 : ℚ) := by
  rw [mulVec_matM]
  simp only [matEntry, if_pos hi, show ¬ (Dval A + 1 ≤ Dval A) by omega, if_false, zero_mul,
    add_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [if_pos (by omega)]; ring

lemma row_last (v : ℕ → ℚ) :
    (matM A *ᵥ (fun j : Fin (Dval A + 2) => v j)) ⟨Dval A + 1, by omega⟩ =
      -(∑ j ∈ range (Dval A + 1), coefC A j * v j) + v (Dval A + 1) := by
  rw [mulVec_matM]
  simp only [matEntry, show ¬ (Dval A + 1 ≤ Dval A) by omega, if_false, one_mul]
  rw [← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [if_pos (by omega)]; ring

/-- **Correctness of the linear algebra step.** -/
theorem solve_correct (rhs : List ℚ)
    (hrhs : ∀ m ≤ Dval A, rhs.getD m 0 = ilin (X ^ m * Ppoly A (reps A)))
    (hlast : rhs.getD (Dval A + 1) 0 = 0) :
    ((ratSolve (sysOf A rhs)).solution.getD []).getD (Dval A + 1) 0 =
      (Cslib.Complexity.ZeroOnePermanent A : ℚ) := by
  have hspec := ratSolve_spec (sysOf A rhs)
  simp only at hspec
  obtain ⟨hsome, hnone⟩ := hspec
  set P := Ppoly A (reps A)
  set PM := (Cslib.Complexity.ZeroOnePermanent A : ℚ)
  let yv : ℕ → ℚ := fun j => if j ≤ Dval A then P.coeff j else PM
  have hy : matM A *ᵥ (fun j : Fin (Dval A + 2) => yv j) = fun i => rhs.getD i.val 0 := by
    funext i
    by_cases hi : (i : ℕ) ≤ Dval A
    · rw [row_le A i hi, hrhs i hi, ilin_X_pow_mul i (Dval A) P (Ppoly_natDegree A)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [yv, if_pos (show j ≤ Dval A by omega)]
    · have hi' : i = ⟨Dval A + 1, by omega⟩ := Fin.ext (by simp only; have := i.2; omega)
      rw [hi', row_last]
      simp only [hlast]
      have : ∑ j ∈ range (Dval A + 1), coefC A j * yv j = PM := by
        refine Eq.trans ?_ (sum_coefC A)
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        simp only [yv, if_pos (show j ≤ Dval A by omega)]
        rfl
      rw [this]
      simp only [yv, show ¬ (Dval A + 1 ≤ Dval A) by omega, if_false]
      ring
  obtain ⟨x, hx⟩ : ∃ x, (ratSolve (sysOf A rhs)).solution = some x := by
    rcases h : (ratSolve (sysOf A rhs)).solution with _ | x
    · refine absurd ⟨fun j => yv j, ?_⟩ (hnone.1 h)
      have := hy
      rw [← toMatrix_sysOf A rhs] at this
      exact this
    · exact ⟨x, rfl⟩
  have hxsol := (hsome x hx).2
  rw [hx, Option.getD_some]
  let xv : ℕ → ℚ := fun j => x.getD j 0
  have hxsol' : matM A *ᵥ (fun j : Fin (Dval A + 2) => xv j) = fun i => rhs.getD i.val 0 := by
    rw [← toMatrix_sysOf A rhs]; exact hxsol
  have hcoef : ∀ j ≤ Dval A, xv j = P.coeff j := by
    have := hilbert_unique (Dval A) (fun j => xv j - P.coeff j) fun m hm => by
      have h1 := congrFun hxsol' ⟨m, by omega⟩
      have h2 := congrFun hy ⟨m, by omega⟩
      rw [row_le A ⟨m, by omega⟩ hm] at h1 h2
      simp only at h1 h2
      have : ∑ j ∈ range (Dval A + 1), yv j / ((m + j : ℕ) + 1 : ℚ) =
          ∑ j ∈ range (Dval A + 1), P.coeff j / ((m + j : ℕ) + 1 : ℚ) := by
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        simp only [yv, if_pos (show j ≤ Dval A by omega)]
      simp only [sub_div, sum_sub_distrib]
      rw [h1, ← this, h2, sub_self]
    intro j hj
    have := this j hj
    linarith
  have h1 := congrFun hxsol' ⟨Dval A + 1, by omega⟩
  rw [row_last] at h1
  simp only [hlast] at h1
  have : ∑ j ∈ range (Dval A + 1), coefC A j * xv j = PM := by
    refine Eq.trans ?_ (sum_coefC A)
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [hcoef j (by omega)]
  change xv (Dval A + 1) = PM
  linarith

end Proof
