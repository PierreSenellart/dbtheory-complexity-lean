import Proof.Algebra
import Proof.Post

/-! # Correctness of `recover` -/

namespace Proof

open Finset

/-- The sum `Z_i` of the weights of the "good" sets. -/
def Zsum (n : ℕ) (h : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ a ∈ range (n + 1), h a * (a.factorial * (2 * n + i - a).factorial)

theorem list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem factorial_dvd_Zsum (n : ℕ) (h : ℕ → ℕ) (i : ℕ) : (n + i).factorial ∣ Zsum n h i := by
  unfold Zsum
  refine Finset.dvd_sum fun a ha => ?_
  have ha : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Nat.factorial_dvd_factorial (by omega)) _) _

theorem cast_Zsum_div (n : ℕ) (h : ℕ → ℕ) (i : ℕ) :
    ((Zsum n h i / (n + i).factorial : ℕ) : ℚ) =
      ∑ a ∈ range (n + 1), (h a : ℚ) * (a.factorial : ℚ) *
        (((2 * n + i - a).factorial : ℚ) / ((n + i).factorial : ℚ)) := by
  rw [Nat.cast_div (factorial_dvd_Zsum n h i) (by positivity), Zsum, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

theorem cast_factorial_div (n i : ℕ) (hi : i ≤ n) :
    (((2 * n + 1).factorial / (n + 1 + i) : ℕ) : ℚ) =
      ((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ) :=
  Nat.cast_div (Nat.dvd_factorial (by omega) (by omega)) (by positivity)

theorem recover_eq (n : ℕ) (h : ℕ → ℕ) (vals : List ℕ)
    (hvals : ∀ i ≤ n, vals.getD i 0 + Zsum n h i = (2 * n + i + 1).factorial) :
    recover n vals = h n := by
  have hT : ∀ i ∈ range (n + 1), (bigT n i (vals.getD i 0) : ℚ) =
      (n.choose i : ℚ) * (((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ)) *
      (∑ a ∈ range (n + 1), (h a : ℚ) * (a.factorial : ℚ) *
        (((2 * n + i - a).factorial : ℚ) / ((n + i).factorial : ℚ))) := by
    intro i hi
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : (2 * n + i + 1).factorial - vals.getD i 0 = Zsum n h i := by
      have := hvals i hi; omega
    rw [bigT, hsub, Nat.cast_mul, Nat.cast_mul, cast_factorial_div n i hi, cast_Zsum_div]
  have hS : ((sumParity n vals 0 : ℕ) : ℚ) - (sumParity n vals 1 : ℕ) =
      (n.factorial : ℚ) ^ 3 * h n := by
    rw [← recovery_identity n h, sumParity, sumParity, list_sum_map_range, list_sum_map_range,
      Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hr : (-1 : ℚ) ^ i * (n.choose i : ℚ) *
        (((2 * n + 1).factorial : ℚ) / ((n + 1 + i : ℕ) : ℚ)) *
        (∑ a ∈ range (n + 1), (h a : ℚ) * (a.factorial : ℚ) *
          (((2 * n + i - a).factorial : ℚ) / ((n + i).factorial : ℚ))) =
        (-1 : ℚ) ^ i * (bigT n i (vals.getD i 0) : ℚ) := by rw [hT i hi]; ring
    rw [hr]
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have : Even i := Nat.even_iff.mpr h0
      simp [h0, this.neg_one_pow]
    · have : Odd i := Nat.odd_iff.mpr h1
      simp [h1, this.neg_one_pow]
  have hge : sumParity n vals 1 ≤ sumParity n vals 0 := by
    have : (0 : ℚ) ≤ ((sumParity n vals 0 : ℕ) : ℚ) - (sumParity n vals 1 : ℕ) := by
      rw [hS]; positivity
    exact_mod_cast sub_nonneg.mp this
  have hS' : sumParity n vals 0 - sumParity n vals 1 = n.factorial ^ 3 * h n := by
    have : (((sumParity n vals 0 - sumParity n vals 1 : ℕ)) : ℚ) =
        ((n.factorial ^ 3 * h n : ℕ) : ℚ) := by
      rw [Nat.cast_sub hge, hS]; push_cast; ring
    exact_mod_cast this
  rw [recover, hS', Nat.mul_div_cancel_left _ (by positivity)]

end Proof
