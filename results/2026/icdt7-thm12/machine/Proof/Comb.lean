import Mathlib

/-!
# Counting lemmas for the positive formula

Generic counting facts, independent of the formula: the decomposition of the columns, the number
of auxiliary assignments, and the reduction modulo `2 ^ t`.
-/

namespace Thm12

theorem colP_lt {n t : ℕ} (j : Fin n) (b : Fin 2) : b.val + 2 * j.val < n * 2 + n * t := by
  have := j.2; have := b.2; omega

theorem colY_lt {n t : ℕ} (j : Fin n) (s : Fin t) : n * 2 + (s.val + t * j.val) < n * 2 + n * t := by
  have h1 : s.val + t * j.val < t * (j.val + 1) := by have := s.2; rw [Nat.mul_succ]; omega
  have h2 : t * (j.val + 1) ≤ n * t := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left _ j.2
  omega

/-- The columns split into the pairs `(p_j, q_j)` and the auxiliary blocks `y_j`. -/
def E (n t : ℕ) :
    (Fin (n * 2 + n * t) → Bool) ≃ (Fin n → Fin 2 → Bool) × (Fin n → Fin t → Bool) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
      Equiv.prodCongr
        ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _))
        ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _))

theorem E_fst {n t : ℕ} (u : Fin (n * 2 + n * t) → Bool) (j : Fin n) (b : Fin 2) :
    (E n t u).1 j b = u ⟨b.val + 2 * j.val, colP_lt j b⟩ := by
  rfl

theorem E_snd {n t : ℕ} (u : Fin (n * 2 + n * t) → Bool) (j : Fin n) (s : Fin t) :
    (E n t u).2 j s = u ⟨n * 2 + (s.val + t * j.val), colY_lt j s⟩ := by
  rfl

/-- Both literals of the pair are true. -/
def both {n : ℕ} (x : Fin n → Fin 2 → Bool) (j : Fin n) : Bool := x j 0 && x j 1

/-- The number of auxiliary assignments: a block is free when both literals of its pair are true,
and all ones otherwise. -/
theorem card_aux (n t : ℕ) (B : Fin n → Bool) :
    (Finset.univ.filter fun y : Fin n → Fin t → Bool => ∀ j s, (B j || y j s) = true).card =
      ∏ j, (if B j then 2 ^ t else 1) := by
  have h : (Finset.univ.filter fun y : Fin n → Fin t → Bool => ∀ j s, (B j || y j s) = true) =
      Fintype.piFinset fun j => Finset.univ.filter fun z : Fin t → Bool =>
        ∀ s, (B j || z s) = true := by
    ext y
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hB : B j
  · simp [hB]
  · have : (Finset.univ.filter fun z : Fin t → Bool => ∀ s, z s = true) = {fun _ => true} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h s => by rw [h]⟩
    simp [hB, this]

/-- The count of a product set. -/
theorem card_filter_prod {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Prop) (Q : X → Y → Prop)
    [DecidablePred A] [∀ x, DecidablePred (Q x)] :
    (Finset.univ.filter fun w : X × Y => A w.1 ∧ Q w.1 w.2).card =
      ∑ x ∈ Finset.univ.filter A, (Finset.univ.filter (Q x)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : A x
  · simp only [hA, true_and, if_true]
    rw [Finset.card_filter]
  · simp [hA]

/-- Modulo `2 ^ t`, only the assignments with no pair of true literals count. -/
theorem sum_prod_mod {n t : ℕ} (ht : 1 ≤ t) (F : Finset (Fin n → Fin 2 → Bool)) :
    (∑ x ∈ F, ∏ j, (if both x j then 2 ^ t else 1)) % 2 ^ t =
      (F.filter fun x => ∀ j, both x j = false).card % 2 ^ t := by
  rw [Finset.sum_nat_mod, Finset.card_filter]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ j, both x j = false
  · rw [if_pos h, Finset.prod_eq_one fun j _ => by simp [h j]]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [if_neg (by push Not; exact ⟨j, hj⟩)]
    have hdvd : 2 ^ t ∣ ∏ j, (if both x j then 2 ^ t else 1) := by
      have := Finset.dvd_prod_of_mem (fun j => if both x j then 2 ^ t else 1) (Finset.mem_univ j)
      simpa [hj] using this
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    simp

end Thm12
