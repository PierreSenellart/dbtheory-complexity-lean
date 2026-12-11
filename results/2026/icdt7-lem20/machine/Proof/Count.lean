import Proof.Shapley
import Proof.Matching
import Spec

/-!
# The count of the reduced instance, and a bound on the counts
-/

namespace Proof

open Problem Finset Cslib.Complexity

theorem numItems_red (A : List (List Bool)) : numItems (red A) = A.length * A.length + 1 := by
  simp [numItems, red, weightList]

theorem weight_red_add_two (A : List (List Bool)) {k : ℕ} (hk : k < A.length * A.length) :
    weight (red A) (k + 2) = edgeWeight A k := by
  simp [weight, red, weightList, List.getD_eq_getElem?_getD, hk]

/-- **The count of the reduced instance**: `(n + 1)! (n² - n)!` times the permanent. -/
theorem count_red (A : List (List Bool)) :
    Problem.count (red A) = mult A.length * ZeroOnePermanent A := by
  set n := A.length with hn
  have hℓ := numItems_red A
  have hplayer : (red A).player = 1 := rfl
  have hcap : (red A).capacity = capOf n := rfl
  have hw1 : weight (red A) (red A).player = 1 := by simp [weight, red]
  have hmem : (red A).player ∈ players (red A) := by simp [players, hplayer]
  have hsh := scaledShapley_item (red A) (by rw [hplayer]) (by rw [hplayer, hℓ]; omega) hw1
  rw [Problem.count, ite_eq_left_of_eq_true _ _ (eq_true hmem), hsh, Int.natAbs_neg, ← Nat.cast_sum, Int.natAbs_natCast,
    hℓ, hplayer, hcap]
  -- reindex the coalitions by the cells
  have hre : ∑ D ∈ ((Icc 1 (n * n + 1)).erase 1).powerset.filter
        (fun D => ∑ i ∈ D, weight (red A) i = capOf n),
        (D.card + 1).factorial * (n * n + 1 - D.card - 1).factorial =
      ∑ E ∈ sols A, (E.card + 1).factorial * (n * n + 1 - E.card - 1).factorial := by
    refine sum_nbij' (fun D => D.image (· - 2)) (fun E => E.image (· + 2)) ?_ ?_ ?_ ?_ ?_
    · intro D hD
      simp only [mem_filter, mem_powerset] at hD
      obtain ⟨hDsub, hDsum⟩ := hD
      have hD2 : ∀ x ∈ D, 2 ≤ x ∧ x ≤ n * n + 1 := fun x hx => by
        have := hDsub hx; simp only [mem_erase, mem_Icc] at this; omega
      simp only [sols, mem_filter, mem_powerset, ← hn]
      refine ⟨fun k hk => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
        have := hD2 x hx
        rw [mem_range]; omega
      · rw [sum_image fun x hx y hy h => by
          have := hD2 x hx; have := hD2 y hy; omega]
        rw [← hDsum]
        refine sum_congr rfl fun x hx => ?_
        have := hD2 x hx
        rw [← weight_red_add_two A (by rw [← hn]; omega)]
        congr 1; omega
    · intro E hE
      simp only [sols, mem_filter, mem_powerset, ← hn] at hE
      obtain ⟨hEsub, hEsum⟩ := hE
      have hE' : ∀ k ∈ E, k < n * n := fun k hk => mem_range.mp (hEsub hk)
      simp only [mem_filter, mem_powerset]
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        have := hE' k hk
        simp only [mem_erase, mem_Icc]; omega
      · rw [sum_image fun x _ y _ h => by simpa using h, ← hEsum]
        exact sum_congr rfl fun k hk => weight_red_add_two A (hE' k hk)
    · intro D hD
      simp only [mem_filter, mem_powerset] at hD
      have hD2 : ∀ x ∈ D, 2 ≤ x := fun x hx => by
        have := hD.1 hx; simp only [mem_erase, mem_Icc] at this; omega
      rw [image_image]
      conv_rhs => rw [← image_id (s := D)]
      exact image_congr fun x hx => by have := hD2 x hx; simp only [Function.comp_apply, id]; omega
    · intro E _
      rw [image_image]
      conv_rhs => rw [← image_id (s := E)]
      exact image_congr fun x _ => by simp
    · intro D hD
      simp only [mem_filter, mem_powerset] at hD
      have hD2 : ∀ x ∈ D, 2 ≤ x := fun x hx => by
        have := hD.1 hx; simp only [mem_erase, mem_Icc] at this; omega
      rw [card_image_of_injOn fun x hx y hy h => by
        have := hD2 x hx; have := hD2 y hy; omega]
  rw [hre, sum_congr rfl fun E hE => by rw [card_of_mem_sols A hE], sum_const, card_sols,
    smul_eq_mul, mult, mul_comm]
  congr 3
  rw [Nat.sub_sub, Nat.add_sub_add_right]

/-- The counts have polynomially many bits. -/
theorem count_lt (I : Instance) :
    Problem.count I < 2 ^ ((Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval (Spec.enc I).length := by
  set x := (Spec.enc I).length with hx
  set ℓ := numItems I with hℓ
  have hlen : ℓ + 1 ≤ x := by
    have h1 := Spec.length_enc I
    have h2 := Spec.length_le_sum I.weights
    simp only [hℓ, numItems]
    omega
  have hc : Problem.count I ≤ (scaledShapley I).natAbs := by
    unfold Problem.count; split_ifs <;> simp
  have hb := natAbs_scaledShapley_le I
  have hf : (ℓ + 1).factorial ≤ 2 ^ ((ℓ + 1) * (ℓ + 1)) := by
    refine (Nat.factorial_le_pow _).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have hexp : (ℓ + 1) + (ℓ + 1) * (ℓ + 1) < (x + 1) ^ 2 := by nlinarith
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  calc Problem.count I ≤ 2 ^ (ℓ + 1) * (ℓ + 1).factorial := hc.trans hb
    _ ≤ 2 ^ (ℓ + 1) * 2 ^ ((ℓ + 1) * (ℓ + 1)) := Nat.mul_le_mul_left _ hf
    _ = 2 ^ ((ℓ + 1) + (ℓ + 1) * (ℓ + 1)) := by rw [← pow_add]
    _ < 2 ^ ((x + 1) ^ 2) := Nat.pow_lt_pow_right (by norm_num) hexp

end Proof
