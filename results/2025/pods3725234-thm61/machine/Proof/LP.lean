import Mathlib
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution

/-!
# Rounding a solution of the cell linear program

The paper's NP upper bound: a counterfactual explanation, if one exists, can be found as a
solution of a linear program. Fix the sign of `zᵢ - Xᵣᵢ` for every reference vector `Xᵣ` and every
coordinate `i` (the *cell* of `z`); on the cell, every `ℓ₁` distance to a reference vector is linear.
The ball constraint and the comparisons of distances (strict or not) become linear constraints in
homogeneous variables `(u, s) = (t z, t)`, and the small-solution theorem for integer inequality
systems (`Matrix.exists_int_mulVec_le`) gives a solution `P / S` of small size.
-/

open Matrix Finset
open scoped Nat

namespace Proof.LP

variable {n R : ℕ}

/-- The `ℓ₁` distance from `z` to the integer reference vector `X r`. -/
noncomputable def D (X : Fin R → Fin n → ℤ) (z : Fin n → ℝ) (r : Fin R) : ℝ :=
  ∑ i, |z i - (X r i : ℝ)|

/-- The sign pattern of the cell of `z`. -/
noncomputable def sgn (X : Fin R → Fin n → ℤ) (z : Fin n → ℝ) (r : Fin R) (i : Fin n) : ℤ :=
  if (X r i : ℝ) ≤ z i then 1 else -1

/-- Row indices: cell rows, comparison rows, and the ball (`false`) and positivity (`true`)
rows. -/
abbrev Rows (R n : ℕ) : Type := (Fin R × Fin n) ⊕ ((Fin R × Fin R) ⊕ Bool)

/-- The constraint matrix, in the variables `u` (`some j`) and `s` (`none`). -/
def mat (X : Fin R → Fin n → ℤ) (σ : Fin R → Fin n → ℤ) (r0 : Fin R) (Λ : ℤ)
    (act : Fin R → Fin R → Bool) : Matrix (Rows R n) (Option (Fin n)) ℤ
  | Sum.inl (r, i), some j => if j = i then -σ r i else 0
  | Sum.inl (r, i), none => σ r i * X r i
  | Sum.inr (Sum.inl (a, b)), some j => if act a b then σ a j - σ b j else 0
  | Sum.inr (Sum.inl (a, b)), none =>
      if act a b then -(∑ i, (σ a i * X a i - σ b i * X b i)) else 0
  | Sum.inr (Sum.inr false), some j => σ r0 j
  | Sum.inr (Sum.inr false), none => -(∑ i, σ r0 i * X r0 i + Λ)
  | Sum.inr (Sum.inr true), some _ => 0
  | Sum.inr (Sum.inr true), none => -1

/-- The right-hand side. -/
def rhs (act : Fin R → Fin R → Bool) (δ : Bool) : Rows R n → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (a, b)) => if act a b && δ then -1 else 0
  | Sum.inr (Sum.inr false) => 0
  | Sum.inr (Sum.inr true) => -1

/-- The homogeneous linear form of the distance to `X r` on a cell. -/
noncomputable def Lhom (X : Fin R → Fin n → ℤ) (σ : Fin R → Fin n → ℤ) (r : Fin R)
    (v : Option (Fin n) → ℝ) : ℝ :=
  ∑ j, (σ r j : ℝ) * (v (some j) - (X r j : ℝ) * v none)

section Rows

variable (X : Fin R → Fin n → ℤ) (σ : Fin R → Fin n → ℤ) (r0 : Fin R) (Λ : ℤ)
  (act : Fin R → Fin R → Bool) (v : Option (Fin n) → ℝ)

theorem row_cell (r : Fin R) (i : Fin n) :
    ((mat X σ r0 Λ act).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inl (r, i)) =
      -((σ r i : ℝ) * (v (some i) - (X r i : ℝ) * v none)) := by
  simp only [mulVec, dotProduct, Fintype.sum_option, map_apply, mat]
  simp only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast
  ring

theorem row_comp (a b : Fin R) :
    ((mat X σ r0 Λ act).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inr (Sum.inl (a, b))) =
      if act a b then Lhom X σ a v - Lhom X σ b v else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_option, map_apply, mat, Lhom]
  split_ifs
  · push_cast
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul,
      Finset.sum_neg_distrib, mul_assoc]
    ring
  · simp

theorem row_ball :
    ((mat X σ r0 Λ act).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inr (Sum.inr false)) =
      Lhom X σ r0 v - (Λ : ℝ) * v none := by
  simp only [mulVec, dotProduct, Fintype.sum_option, map_apply, mat, Lhom]
  push_cast
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul,
    Finset.sum_neg_distrib, mul_assoc, add_mul]
  ring

theorem row_pos :
    ((mat X σ r0 Λ act).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inr (Sum.inr true)) = -v none := by
  simp [mulVec, dotProduct, Fintype.sum_option, map_apply, mat]

end Rows

theorem abs_eq_sgn_mul {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {w : ℝ} (h : 0 ≤ (σ : ℝ) * w) :
    |w| = (σ : ℝ) * w := by
  rcases hσ with rfl | rfl
  · simp only [Int.cast_one, one_mul] at h ⊢
    exact abs_of_nonneg h
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_nonneg] at h ⊢
    exact abs_of_nonpos h

theorem sgn_cases (X : Fin R → Fin n → ℤ) (z : Fin n → ℝ) (r : Fin R) (i : Fin n) :
    sgn X z r i = 1 ∨ sgn X z r i = -1 := by
  unfold sgn
  split_ifs <;> simp

theorem sgn_mul_nonneg (X : Fin R → Fin n → ℤ) (z : Fin n → ℝ) (r : Fin R) (i : Fin n) :
    0 ≤ (sgn X z r i : ℝ) * (z i - X r i) := by
  unfold sgn
  split_ifs with h
  · simp only [Int.cast_one, one_mul, sub_nonneg]
    exact h
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_nonneg, sub_nonpos]
    exact (not_le.1 h).le

/-- On the cell, the distance is the linear form. -/
theorem D_eq_Lhom (X : Fin R → Fin n → ℤ) (σ : Fin R → Fin n → ℤ)
    (hσ : ∀ r i, σ r i = 1 ∨ σ r i = -1) (v : Option (Fin n) → ℝ) (hs : 0 < v none)
    (hcell : ∀ r i, 0 ≤ (σ r i : ℝ) * (v (some i) - (X r i : ℝ) * v none)) (r : Fin R) :
    D X (fun i => v (some i) / v none) r * v none = Lhom X σ r v := by
  unfold D Lhom
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : v (some j) / v none - (X r j : ℝ) = (v (some j) - (X r j : ℝ) * v none) / v none := by
    field_simp
  have h0 : 0 ≤ (σ r j : ℝ) * (v (some j) / v none - (X r j : ℝ)) := by
    rw [hw, mul_div_assoc']
    exact div_nonneg (hcell r j) hs.le
  rw [abs_eq_sgn_mul (hσ r j) h0, hw]
  field_simp

/-- The size bound of the rounded solution. -/
def bnd (n R B : ℕ) : ℕ :=
  (2 * (n + 1) + (R * n + (R * R + 2)))! *
    ((R * n + (R * R + 2)) * (2 * B + 2 + 1) ^ 2 + 1) ^ (2 * (n + 1) + (R * n + (R * R + 2)))

/-- **Rounding.** -/
theorem round (X : Fin R → Fin n → ℤ) (r0 : Fin R) (Λ : ℤ) (act : Fin R → Fin R → Bool)
    (δ : Bool) (B : ℕ) (hB : ∀ r, ∑ i, |X r i| + |Λ| ≤ B) (z : Fin n → ℝ)
    (hball : D X z r0 ≤ Λ)
    (hC : ∀ a b, act a b = true → if δ then D X z a < D X z b else D X z a ≤ D X z b) :
    ∃ (S : ℤ) (P : Fin n → ℤ), 0 < S ∧ S ≤ bnd n R B ∧ (∀ i, |P i| ≤ bnd n R B) ∧
      D X (fun i => (P i : ℝ) / S) r0 ≤ Λ ∧
      ∀ a b, act a b = true →
        if δ then D X (fun i => (P i : ℝ) / S) a < D X (fun i => (P i : ℝ) / S) b
        else D X (fun i => (P i : ℝ) / S) a ≤ D X (fun i => (P i : ℝ) / S) b := by
  classical
  set σ := sgn X z with hσdef
  have hσ : ∀ r i, σ r i = 1 ∨ σ r i = -1 := sgn_cases X z
  -- the scaling factor
  obtain ⟨t, ht1, ht⟩ : ∃ t : ℝ, 1 ≤ t ∧ ∀ a b, act a b = true → δ = true →
      1 ≤ t * (D X z b - D X z a) := by
    refine ⟨1 + ∑ p : Fin R × Fin R, if act p.1 p.2 && δ then 1 / (D X z p.2 - D X z p.1) else 0,
      ?_, ?_⟩
    · have : 0 ≤ ∑ p : Fin R × Fin R,
          (if act p.1 p.2 && δ then 1 / (D X z p.2 - D X z p.1) else 0) := by
        refine Finset.sum_nonneg fun p _ => ?_
        split_ifs with h
        · simp only [Bool.and_eq_true] at h
          have := hC p.1 p.2 h.1
          rw [if_pos h.2] at this
          exact (one_div_pos.2 (sub_pos.2 this)).le
        · exact le_rfl
      linarith
    · intro a b hab hδ
      have hgap : 0 < D X z b - D X z a := by
        have := hC a b hab
        rw [if_pos hδ] at this
        exact sub_pos.2 this
      have hle : 1 / (D X z b - D X z a) ≤ ∑ p : Fin R × Fin R,
          (if act p.1 p.2 && δ then 1 / (D X z p.2 - D X z p.1) else 0) := by
        have := Finset.single_le_sum (s := Finset.univ)
          (f := fun p : Fin R × Fin R =>
            if act p.1 p.2 && δ then 1 / (D X z p.2 - D X z p.1) else 0) (fun p _ => by
              split_ifs with h
              · simp only [Bool.and_eq_true] at h
                have := hC p.1 p.2 h.1
                rw [if_pos h.2] at this
                exact (one_div_pos.2 (sub_pos.2 this)).le
              · exact le_rfl) (Finset.mem_univ (a, b))
        simpa [hab, hδ] using this
      calc (1 : ℝ) = (1 / (D X z b - D X z a)) * (D X z b - D X z a) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hgap.le
  -- the real solution
  let v : Option (Fin n) → ℝ := fun o => match o with
    | some j => t * z j
    | none => t
  have hvnone : v none = t := rfl
  have hvsome : ∀ j, v (some j) = t * z j := fun _ => rfl
  have ht0 : 0 < t := by linarith
  have hzv : (fun i => v (some i) / v none) = z := by
    funext i
    rw [hvsome, hvnone]
    field_simp
  have hcellv : ∀ r i, 0 ≤ (σ r i : ℝ) * (v (some i) - (X r i : ℝ) * v none) := by
    intro r i
    rw [hvsome, hvnone, show t * z i - (X r i : ℝ) * t = t * (z i - X r i) by ring,
      mul_left_comm]
    exact mul_nonneg ht0.le (sgn_mul_nonneg X z r i)
  have hLv : ∀ r, Lhom X σ r v = t * D X z r := by
    intro r
    rw [← D_eq_Lhom X σ hσ v (by rw [hvnone]; exact ht0) hcellv r, hzv, hvnone, mul_comm]
  have hfeas : (mat X σ r0 Λ act).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
      fun i => ((rhs act δ i : ℤ) : ℝ) := by
    intro row
    rcases row with ⟨r, i⟩ | ⟨a, b⟩ | _ | _
    · rw [row_cell]
      simp only [rhs, Int.cast_zero, neg_nonpos]
      exact hcellv r i
    · rw [row_comp, hLv, hLv]
      simp only [rhs]
      by_cases hab : act a b = true
      · rw [if_pos hab]
        cases hδ : δ
        · have := hC a b hab
          rw [hδ] at this
          simp only [Bool.false_eq_true, if_false] at this
          simp only [Bool.and_false, Bool.false_eq_true, if_false, Int.cast_zero]
          nlinarith
        · have := ht a b hab hδ
          simp only [hab, Bool.and_true, if_true, Int.cast_neg, Int.cast_one]
          linarith
      · rw [if_neg hab]
        simp [hab]
    · rw [row_ball, hLv, hvnone]
      simp only [rhs, Int.cast_zero]
      have := mul_le_mul_of_nonneg_left hball ht0.le
      linarith
    · rw [row_pos, hvnone]
      simp only [rhs, Int.cast_neg, Int.cast_one, neg_le_neg_iff]
      exact ht1
  -- entry bounds
  have hXB : ∀ r i, |X r i| ≤ B := by
    intro r i
    have h1 := hB r
    have h2 : |X r i| ≤ ∑ j, |X r j| :=
      Finset.single_le_sum (f := fun j => |X r j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := abs_nonneg Λ
    linarith
  have hsumB : ∀ r, ∑ j, |σ r j * X r j| ≤ B := by
    intro r
    have h1 := hB r
    have : ∑ j, |σ r j * X r j| = ∑ j, |X r j| :=
      Finset.sum_congr rfl fun j _ => by
        rcases hσ r j with h | h <;> rw [h] <;> simp
    have h3 := abs_nonneg Λ
    linarith
  have hentry : ∀ row col, |mat X σ r0 Λ act row col| ≤ ((2 * B + 2 : ℕ) : ℤ) := by
    intro row col
    push_cast
    have hB0 : (0 : ℤ) ≤ B := Int.natCast_nonneg B
    rcases row with ⟨r, i⟩ | ⟨a, b⟩ | _ | _ <;> rcases col with _ | j
    · simp only [mat]
      rw [abs_mul]
      rcases hσ r i with h | h <;> rw [h] <;> simp only [abs_one, abs_neg, one_mul] <;>
        linarith [hXB r i]
    · simp only [mat]
      split_ifs
      · rcases hσ r i with h | h <;> rw [h] <;> simp <;> linarith
      · simp; linarith
    · simp only [mat]
      split_ifs
      · rw [abs_neg]
        have := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
            abs_sub (σ a i * X a i) (σ b i * X b i))
        rw [Finset.sum_add_distrib] at this
        linarith [hsumB a, hsumB b]
      · simp; linarith
    · simp only [mat]
      split_ifs
      · rcases hσ a j with h | h <;> rcases hσ b j with h' | h' <;> rw [h, h'] <;> simp <;>
          linarith
      · simp; linarith
    · simp only [mat]
      rw [abs_neg]
      have := abs_add_le (∑ i, σ r0 i * X r0 i) Λ
      have := Finset.abs_sum_le_sum_abs (fun i => σ r0 i * X r0 i) Finset.univ
      have h2 : ∑ j, |σ r0 j * X r0 j| + |Λ| ≤ B := by
        have : ∑ j, |σ r0 j * X r0 j| = ∑ j, |X r0 j| :=
          Finset.sum_congr rfl fun j _ => by
            rcases hσ r0 j with h | h <;> rw [h] <;> simp
        rw [this]; exact hB r0
      linarith
    · simp only [mat]
      rcases hσ r0 j with h | h <;> rw [h] <;> simp <;> linarith
    · simp [mat]; linarith
    · simp [mat]; linarith
  have hrhs : ∀ row : Rows R n, |rhs act δ row| ≤ ((2 * B + 2 : ℕ) : ℤ) := by
    intro row
    push_cast
    have hB0 : (0 : ℤ) ≤ B := Int.natCast_nonneg B
    rcases row with ⟨r, i⟩ | ⟨a, b⟩ | _ | _ <;> simp only [rhs]
    · simp; linarith
    · split_ifs <;> simp <;> linarith
    · simp; linarith
    · simp; linarith
  obtain ⟨d, p, hd, hAp, hdB, hpB⟩ := exists_int_mulVec_le (K := ℝ) hentry hrhs hfeas
  have hcard : 2 * Fintype.card (Option (Fin n)) + Fintype.card (Rows R n) =
      2 * (n + 1) + (R * n + (R * R + 2)) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_bool]
  have hcard' : Fintype.card (Rows R n) = R * n + (R * R + 2) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [hcard, hcard'] at hdB hpB
  -- the rounded point
  set pR : Option (Fin n) → ℝ := fun o => (p o : ℝ) with hpR
  have hrow : ∀ row : Rows R n, ((mat X σ r0 Λ act).map (Int.cast : ℤ → ℝ) *ᵥ pR) row ≤
      (d : ℝ) * (rhs act δ row : ℝ) := by
    intro row
    have := hAp row
    have h2 : (((mat X σ r0 Λ act) *ᵥ p) row : ℝ) ≤ ((d • rhs act δ) row : ℝ) := by
      exact_mod_cast this
    rw [show ((mat X σ r0 Λ act).map (Int.cast : ℤ → ℝ) *ᵥ pR) row =
      (((mat X σ r0 Λ act) *ᵥ p) row : ℝ) by
        simp only [mulVec, dotProduct, map_apply, pR]
        push_cast
        rfl]
    simpa using h2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hS : d ≤ p none := by
    have := hrow (Sum.inr (Sum.inr true))
    rw [row_pos] at this
    simp only [rhs, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_le_neg_iff, pR] at this
    exact_mod_cast this
  have hSpos : 0 < p none := lt_of_lt_of_le hd hS
  have hSR : (0 : ℝ) < pR none := by simp only [pR]; exact_mod_cast hSpos
  have hcellp : ∀ r i, 0 ≤ (σ r i : ℝ) * (pR (some i) - (X r i : ℝ) * pR none) := by
    intro r i
    have := hrow (Sum.inl (r, i))
    rw [row_cell] at this
    simp only [rhs, Int.cast_zero, mul_zero, neg_nonpos] at this
    exact this
  have hzp : (fun i => (p (some i) : ℝ) / (p none : ℝ)) = fun i => pR (some i) / pR none := rfl
  have hDp : ∀ r, D X (fun i => (p (some i) : ℝ) / (p none : ℝ)) r * pR none = Lhom X σ r pR := by
    intro r
    rw [hzp]
    exact D_eq_Lhom X σ hσ pR hSR hcellp r
  refine ⟨p none, fun i => p (some i), hSpos, ?_, fun i => hpB (some i), ?_, ?_⟩
  · have := hpB none
    rw [abs_of_pos hSpos] at this
    exact this
  · have := hrow (Sum.inr (Sum.inr false))
    rw [row_ball, ← hDp] at this
    simp only [rhs, Int.cast_zero, mul_zero, sub_nonpos] at this
    exact le_of_mul_le_mul_right this hSR
  · intro a b hab
    have := hrow (Sum.inr (Sum.inl (a, b)))
    rw [row_comp, if_pos hab, ← hDp, ← hDp] at this
    cases hδ : δ
    · simp only [rhs, hab, hδ, Bool.and_false, Bool.false_eq_true, if_false, Int.cast_zero,
        mul_zero, ← sub_mul] at this
      simp only [Bool.false_eq_true, if_false]
      by_contra hcon
      push Not at hcon
      have := mul_pos (sub_pos.2 hcon) hSR
      linarith
    · simp only [rhs, hab, hδ, Bool.and_true, if_true, Int.cast_neg, Int.cast_one, mul_neg,
        mul_one, ← sub_mul] at this
      simp only [if_true]
      have h3 : (D X (fun i => (p (some i) : ℝ) / (p none : ℝ)) a -
          D X (fun i => (p (some i) : ℝ) / (p none : ℝ)) b) * pR none < 0 := by linarith
      have := (mul_neg_iff.1 h3)
      rcases this with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · linarith

end Proof.LP
