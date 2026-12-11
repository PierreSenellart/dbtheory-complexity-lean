import Proof.Threshold

namespace Proof

open Finset Problem

/-- `∑_{j < n} w_j · r_j` for a list of naturals `r`. -/
def lin (n : ℕ) (r : List ℕ) (w : ℕ → ℚ) : ℚ := ∑ j ∈ range n, w j * ((r.getD j 0 : ℕ) : ℚ)

theorem lin_cons (n : ℕ) (x : ℕ) (r : List ℕ) (w : ℕ → ℚ) :
    lin (n + 1) (x :: r) w = w 0 * x + lin n r (fun j => w (j + 1)) := by
  unfold lin
  rw [sum_range_succ', add_comm]
  simp

theorem lin_nonneg (n : ℕ) (r : List ℕ) {w : ℕ → ℚ} (hw : ∀ j, 0 ≤ w j) : 0 ≤ lin n r w :=
  sum_nonneg fun j _ => mul_nonneg (hw j) (Nat.cast_nonneg _)

theorem lin_replicate (n : ℕ) (w : ℕ → ℚ) : lin n (List.replicate n 0) w = 0 := by
  unfold lin
  refine sum_eq_zero fun j _ => ?_
  simp

variable (ψ : Cslib.Logic.PL.CNF ℕ)

/-- Score of the row `A`. -/
def SA (w : ℕ → ℚ) : ℚ := lin ((nums ψ).length + 3) (rowA ψ) w
/-- Score of the row `B`. -/
def SB (w : ℕ → ℚ) : ℚ := lin ((nums ψ).length + 3) (rowB ψ) w

theorem weightOf_cons_zero {n : ℕ} (a : Fin 2) (u : Fin n → Fin 2) :
    weightOf (Fin.cons a u : Fin (n + 1) → Fin 2) 0 = ((a : ℕ) : ℚ) := by
  simp [weightOf]

theorem weightOf_cons_succ {n : ℕ} (a : Fin 2) (u : Fin n → Fin 2) :
    (fun j => weightOf (Fin.cons a u : Fin (n + 1) → Fin 2) (j + 1)) = weightOf u := by
  funext j
  unfold weightOf
  by_cases h : j < n
  · rw [dif_pos (by omega), dif_pos h]
    have : (⟨j + 1, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨j, h⟩ := rfl
    rw [this, Fin.cons_succ]
  · rw [dif_neg (by omega), dif_neg h]

theorem weightOf_eq_ext {n : ℕ} (u : Fin n → Fin 2) (k : ℕ) :
    weightOf u k = ((ext u k : ℕ) : ℚ) := by
  unfold weightOf ext
  split <;> simp

theorem lin_nums (u : Fin (nums ψ).length → Fin 2) :
    lin (nums ψ).length (nums ψ) (weightOf u) = ((xs ψ (ext u) : ℕ) : ℚ) := by
  unfold lin xs
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [weightOf_eq_ext]

theorem SA_cons (e s f : Fin 2) (u : Fin (nums ψ).length → Fin 2) :
    SA ψ (weightOf (Fin.cons e (Fin.cons s (Fin.cons f u)) :
      Fin ((nums ψ).length + 3) → Fin 2)) = ((s : ℕ) * thrT ψ : ℕ) := by
  unfold SA rowA
  rw [lin_cons, weightOf_cons_succ, lin_cons, weightOf_cons_succ, lin_cons, weightOf_cons_succ,
    lin_replicate, weightOf_cons_zero, weightOf_cons_zero, weightOf_cons_zero]
  push_cast
  ring

theorem SB_cons (e s f : Fin 2) (u : Fin (nums ψ).length → Fin 2) :
    SB ψ (weightOf (Fin.cons e (Fin.cons s (Fin.cons f u)) :
      Fin ((nums ψ).length + 3) → Fin 2)) =
      ((e : ℕ) * thrE ψ + (f : ℕ) * thrT ψ + xs ψ (ext u) : ℕ) := by
  unfold SB rowB
  rw [lin_cons, weightOf_cons_succ, lin_cons, weightOf_cons_succ, lin_cons, weightOf_cons_succ,
    lin_nums, weightOf_cons_zero, weightOf_cons_zero, weightOf_cons_zero]
  push_cast
  ring

theorem prec_iff (e s f : Fin 2) (u : Fin (nums ψ).length → Fin 2) :
    SB ψ (weightOf (Fin.cons e (Fin.cons s (Fin.cons f u)) :
      Fin ((nums ψ).length + 3) → Fin 2)) <
    SA ψ (weightOf (Fin.cons e (Fin.cons s (Fin.cons f u)) :
      Fin ((nums ψ).length + 3) → Fin 2)) ↔
      (e : ℕ) * thrE ψ + (f : ℕ) * thrT ψ + xs ψ (ext u) < (s : ℕ) * thrT ψ := by
  rw [SA_cons, SB_cons, Nat.cast_lt]

/-- **The precedence count**: row `B` is ranked before row `A` for `2 ^ ℓ` plus the number of
selections summing to the target among the `0/1` weight vectors. -/
theorem card_prec :
    #{u : Fin ((nums ψ).length + 3) → Fin 2 | SB ψ (weightOf u) < SA ψ (weightOf u)} =
      2 ^ (nums ψ).length +
        #{u : Fin (nums ψ).length → Fin 2 | xs ψ (ext u) = tgt ψ} := by
  rw [card_cons, card_cons, card_cons, card_cons, card_cons, card_cons, card_cons]
  simp only [prec_iff, Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add]
  rw [← card_thr]
  simp
  all_goals (intro x; omega)

end Proof
