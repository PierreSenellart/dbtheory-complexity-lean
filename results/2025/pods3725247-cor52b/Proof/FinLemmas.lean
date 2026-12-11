import Spec

/-!
# Generic lemmas on `Fin`, counts and binary numbers
-/

namespace Proof

open Classical

/-- A downward closed predicate on `Fin N` is an initial segment, of length its count. -/
theorem down_iff {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (hP : ∀ i j : Fin N, j ≤ i → P i → P j)
    (j : Fin N) : P j ↔ (j : ℕ) < (Finset.univ.filter P).card := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter P := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hP j i hi hj
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hj
    by_contra hn
    have hsub : Finset.univ.filter P ⊆ Finset.Iio j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Iio]
      by_contra hij
      exact hn (hP i j (le_of_not_gt hij) hi)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem cnt_eq_card {N : ℕ} (p : Fin N → Bool) :
    Spec.cnt p = (Finset.univ.filter fun i => p i = true).card := rfl

/-- The number with a single bit. -/
theorem num_single {N : ℕ} (p0 : Fin N) :
    Spec.num (fun p : Fin N => decide (p = p0)) = 2 ^ (p0 : ℕ) := by
  have h : (2 ^ (p0 : ℕ)) < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) p0.isLt
  rw [← Spec.num_eq h]
  congr 1
  funext p
  rw [Nat.testBit_two_pow]
  by_cases hp : p = p0
  · subst hp; simp
  · have : (p0 : ℕ) ≠ p := fun e => hp (Fin.ext e.symm)
    simp [hp, this]

/-- The number with all bits set. -/
theorem num_true (N : ℕ) : Spec.num (fun _ : Fin N => true) = 2 ^ N - 1 := by
  have h : 2 ^ N - 1 < 2 ^ N := by
    have := Nat.one_le_two_pow (n := N)
    omega
  rw [← Spec.num_eq h]
  congr 1
  funext p
  rw [Nat.testBit_two_pow_sub_one]
  simp [p.isLt]

/-- The number with no bit set. -/
theorem num_false (N : ℕ) : Spec.num (fun _ : Fin N => false) = 0 := by
  simp [Spec.num]

theorem comp_vec3 {α β : Type} (f : α → β) (a b c : α) :
    f ∘ ![a, b, c] = ![f a, f b, f c] := by
  funext i
  fin_cases i <;> rfl

theorem comp_vec1 {α β : Type} (f : α → β) (a : α) : f ∘ ![a] = ![f a] := by
  funext i
  fin_cases i; rfl

end Proof

namespace Proof

theorem num_eq_zero_of {N : ℕ} (b : Fin N → Bool) (h : ∀ p, b p = false) : Spec.num b = 0 := by
  have : b = fun _ => false := funext h
  rw [this, num_false]

theorem num_eq_all_of {N : ℕ} (b : Fin N → Bool) (h : ∀ p, b p = true) :
    Spec.num b = 2 ^ N - 1 := by
  have : b = fun _ => true := funext h
  rw [this, num_true]

theorem num_eq_single_of {N : ℕ} (b : Fin N → Bool) (p0 : Fin N) (h : ∀ p, b p = true ↔ p = p0) :
    Spec.num b = 2 ^ (p0 : ℕ) := by
  have : b = fun p => decide (p = p0) := funext fun p => by
    rw [Bool.eq_iff_iff, h, decide_eq_true_iff]
  rw [this, num_single]

end Proof
