import Spec

/-!
# Binary numerals read least significant digit first
-/

namespace FCD

open Spec

theorem bitsVal_cons (b : Bool) (bs : List Bool) : bitsVal (b :: bs) = b.toNat + 2 * bitsVal bs :=
  rfl

theorem bitsVal_eq_zero_iff : ∀ (xs : List Bool), bitsVal xs = 0 ↔ ∀ i, xs.getD i false = false
  | [] => by simp [bitsVal]
  | b :: bs => by
    rw [bitsVal_cons]
    have ih := bitsVal_eq_zero_iff bs
    constructor
    · intro h i
      cases i with
      | zero => cases b <;> simp_all
      | succ i =>
        have : bitsVal bs = 0 := by omega
        simpa using ih.mp this i
    · intro h
      have hb : b = false := by simpa using h 0
      have : bitsVal bs = 0 := ih.mpr fun i => by simpa using h (i + 1)
      subst hb; simp [this]

/-- Two digit strings denote the same number iff they agree digit by digit (missing digits
being `0`). -/
theorem bitsVal_eq_iff : ∀ (xs ys : List Bool),
    bitsVal xs = bitsVal ys ↔ ∀ i, xs.getD i false = ys.getD i false
  | [], ys => by
    rw [show bitsVal [] = 0 from rfl, eq_comm, bitsVal_eq_zero_iff]
    simp only [List.getD_nil]
    exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
  | x :: xs, [] => by
    rw [show bitsVal [] = 0 from rfl, bitsVal_eq_zero_iff]
    simp
  | x :: xs, y :: ys => by
    rw [bitsVal_cons, bitsVal_cons]
    have ih := bitsVal_eq_iff xs ys
    constructor
    · intro h
      have hxy : x = y := by
        cases x <;> cases y
        · rfl
        · simp only [Bool.toNat_false, Bool.toNat_true] at h; omega
        · simp only [Bool.toNat_false, Bool.toNat_true] at h; omega
        · rfl
      subst hxy
      have : bitsVal xs = bitsVal ys := by omega
      intro i
      cases i with
      | zero => rfl
      | succ i => simpa using ih.mp this i
    · intro h
      have hxy : x = y := by simpa using h 0
      have : bitsVal xs = bitsVal ys := ih.mpr fun i => by simpa using h (i + 1)
      subst hxy; rw [this]

end FCD
