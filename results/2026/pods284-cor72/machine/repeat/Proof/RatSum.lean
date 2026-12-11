import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.PolyTime

/-!
# The sum of a list of rationals is computable in polynomial time

By a left fold of additions. The numerator of a partial sum has at most as many bits as the
numerators and denominators of the summands, plus two per summand, and its denominator at most
as many bits as the denominators of the summands, plus one.
-/

namespace Problem

open Turing.MultiTapeTM ComputableInPolyTime

/-- Bits charged to one summand. -/
def ratCost (a : ℚ) : ℕ := a.num.natAbs.size + a.den.size + 2

theorem ratCost_le (a : ℚ) : ratCost a ≤ (encRat a).length := by
  rw [length_encRat, ratCost]; omega

theorem size_add_le' (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rcases le_total a b with h | h
  · have : a + b ≤ 2 * b := by omega
    refine (Nat.size_le_size this).trans ?_
    have := Nat.size_mul_le 2 b
    have h2 : (2 : ℕ).size = 2 := by decide
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp at h; subst h; simp
    · rw [Nat.size_le]
      have := Nat.lt_size_self b
      calc 2 * b < 2 * 2 ^ b.size := by omega
        _ = 2 ^ (b.size + 1) := by ring
        _ ≤ 2 ^ (max a.size b.size + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have : a + b ≤ 2 * a := by omega
    refine (Nat.size_le_size this).trans ?_
    rw [Nat.size_le]
    have := Nat.lt_size_self a
    calc 2 * a < 2 * 2 ^ a.size := by omega
      _ = 2 ^ (a.size + 1) := by ring
      _ ≤ 2 ^ (max a.size b.size + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem sum_le_of_prefix {l l' : List ℚ} (h : l <+: l') (f : ℚ → ℕ) :
    (l.map f).sum ≤ (l'.map f).sum := by
  obtain ⟨t, rfl⟩ := h
  simp

theorem ratSum_invariant (consumed : List ℚ) (s a : ℚ)
    (hn : s.num.natAbs.size ≤ (consumed.map ratCost).sum)
    (hd : s.den.size ≤ 1 + (consumed.map fun q => q.den.size).sum) :
    (s + a).num.natAbs.size ≤ ((consumed ++ [a]).map ratCost).sum ∧
      (s + a).den.size ≤ 1 + ((consumed ++ [a]).map fun q => q.den.size).sum := by
  have hcd : (consumed.map fun q => q.den.size).sum ≤ (consumed.map ratCost).sum := by
    refine List.sum_le_sum fun q _ => ?_
    unfold ratCost; omega
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  constructor
  · refine (Nat.size_le_size (Rat.natAbs_num_add_le s a)).trans ?_
    refine (size_add_le' _ _).trans ?_
    have h1 := Nat.size_mul_le s.num.natAbs a.den
    have h2 := Nat.size_mul_le a.num.natAbs s.den
    have hra : ratCost a = a.num.natAbs.size + a.den.size + 2 := rfl
    omega
  · refine (Nat.size_le_size (Rat.den_add_le s a)).trans ?_
    have := Nat.size_mul_le s.den a.den
    omega

/-- **The sum of a list of rationals is computable in polynomial time.** -/
@[fun_prop]
theorem rat_sum : ComputableInPolyTime List.sum (encList encRat) encRat := by
  have hstep : ComputableInPolyTime (fun p : ℚ × ℚ => p.1 + p.2) (encPair encRat encRat) encRat :=
    rat_add
  have h := foldl_spec (encA := encRat) (encL := encList encRat) (encB := encRat)
    (list := fun l : List ℚ => l) (init := fun _ => (0 : ℚ)) (step := fun s a => s + a)
    id' (const 0) hstep
    (fun _ consumed s => s.num.natAbs.size ≤ (consumed.map ratCost).sum ∧
      s.den.size ≤ 1 + (consumed.map fun q => q.den.size).sum)
    (fun _ => by simp)
    (fun _ consumed s a _ hs => ratSum_invariant consumed s a hs.1 hs.2)
    (size := fun l => 3 * (encList encRat l).length + 4)
    ((PolyBounded.self.mul (PolyBounded.const 3)).add (PolyBounded.const 4) |>.mono
      (fun l => by simp [mul_comm]))
    (fun l consumed s hpre hs => by
      rw [length_encRat]
      have h1 := sum_le_of_prefix hpre ratCost
      have h2 := sum_le_of_prefix hpre (fun q => q.den.size)
      have h3 : (l.map ratCost).sum ≤ (encList encRat l).length :=
        (List.sum_le_sum fun q _ => ratCost_le q).trans (sum_length_le_length_encList encRat l)
      have h4 : (l.map fun q => q.den.size).sum ≤ (l.map ratCost).sum :=
        List.sum_le_sum fun q _ => by unfold ratCost; omega
      omega)
  simpa only [← List.sum_eq_foldl] using h.1

@[fun_prop]
theorem rat_sum' {α : Type} {input : α ↪ List Bool} {l : α → List ℚ}
    (hl : ComputableInPolyTime l input (encList encRat)) :
    ComputableInPolyTime (fun a => (l a).sum) input encRat :=
  rat_sum.comp hl

end Problem
