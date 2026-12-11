import Mathlib

/-!
# Bit lists
-/

namespace Proof

/-- Value of an LSB-first bit list. -/
def valBits : List Bool → ℕ
  | [] => 0
  | b :: l => 2 * valBits l + b.toNat

theorem valBits_cons (b : Bool) (l : List Bool) : valBits (b :: l) = Nat.bit b (valBits l) := by
  rw [Nat.bit_val]; rfl

theorem valBits_bits (x : ℕ) : valBits (Nat.bits x) = x := by
  induction x using Nat.binaryRec' with
  | zero => simp [valBits]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, valBits_cons, ih]

/-- Xor of two bit lists, the shorter one padded with zeros. -/
def xorPad : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a != b) :: xorPad as bs
  | a :: as, [] => a :: xorPad as []
  | [], bs => bs

/-- Xor of the first list with the corresponding prefix of the second. -/
def xorPre : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a != b) :: xorPre as bs
  | a :: as, [] => a :: xorPre as []
  | [], _ => []

theorem xorPad_eq (c q : List Bool) : xorPad c q = xorPre c q ++ q.drop c.length := by
  induction c generalizing q with
  | nil => simp [xorPad, xorPre]
  | cons a as ih =>
    cases q with
    | nil => simp [xorPad, xorPre, ih]
    | cons b bs => simp [xorPad, xorPre, ih]

theorem xorPre_length (c q : List Bool) : (xorPre c q).length = c.length := by
  induction c generalizing q with
  | nil => simp [xorPre]
  | cons a as ih => cases q <;> simp [xorPre, ih]

theorem valBits_xorPad (l1 l2 : List Bool) : valBits (xorPad l1 l2) = valBits l1 ^^^ valBits l2 := by
  induction l1 generalizing l2 with
  | nil => simp [xorPad, valBits]
  | cons a as ih =>
    cases l2 with
    | nil =>
      simp only [xorPad, valBits_cons, ih]
      simp [valBits]
    | cons b bs => rw [xorPad, valBits_cons, valBits_cons, valBits_cons, Nat.xor_bit, ih]

theorem strip_len (L : List Bool) :
    (L.reverse.dropWhile (fun b => b == false)).length = Nat.size (valBits L) := by
  induction L with
  | nil => simp [valBits]
  | cons b L ih =>
    rw [List.reverse_cons, List.dropWhile_append, valBits_cons]
    by_cases h0 : valBits L = 0
    · have hE : (L.reverse.dropWhile (fun b => b == false)).isEmpty = true := by
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff, ih, h0]; rfl
      rw [if_pos hE, h0]
      cases b <;> simp [Nat.bit]
    · have hE : (L.reverse.dropWhile (fun b => b == false)).isEmpty = false := by
        rw [Bool.eq_false_iff, Ne, List.isEmpty_iff, ← List.length_eq_zero_iff, ih,
          Nat.size_eq_zero]
        exact h0
      rw [if_neg (by rw [hE]; simp), List.length_append, ih,
        Nat.size_bit (Nat.bit_ne_zero _ h0)]
      simp

end Proof
