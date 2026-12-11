import Problem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
# Decoding the natural number `Problem.encodeRat v` back to `v`, in polynomial time
-/

namespace Proof

open Turing.MultiTapeTM

theorem encode_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  simp [Encodable.encode, Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.natSumNatEquivNat]
  show Nat.bit false n = 2 * n
  simp [Nat.bit]

theorem encode_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  simp [Encodable.encode, Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.natSumNatEquivNat]

/-- Inverse of the zigzag code. -/
def decInt (a : ℕ) : ℤ := if a % 2 = 0 then ((a / 2 : ℕ) : ℤ) else -((a / 2 : ℕ) : ℤ) - 1

theorem decInt_encode (z : ℤ) : decInt (Encodable.encode z) = z := by
  cases z with
  | ofNat n => rw [encode_ofNat]; simp [decInt]
  | negSucc n =>
    rw [encode_negSucc]; simp only [decInt]
    rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
    simp [Int.negSucc_eq]; ring

/-- Decoding a natural number into a rational number. -/
def decodeRat (c : ℕ) : ℚ := Rat.divInt (decInt c.unpair.1) (c.unpair.2 : ℤ)

theorem decodeRat_encodeRat (v : ℚ) : decodeRat (Problem.encodeRat v) = v := by
  simp only [decodeRat, Problem.encodeRat, Nat.unpair_pair, decInt_encode]
  exact Rat.num_divInt_den v

namespace ComputableInPolyTime

open Turing.MultiTapeTM.ComputableInPolyTime

theorem binary_unpair : ComputableInPolyTime Nat.unpair encNat (encPair encNat encNat) := by
  have hs : ComputableInPolyTime (fun c : ℕ => c - c.sqrt * c.sqrt) encNat encNat :=
    binary_sub' id' (binary_mul' binary_sqrt binary_sqrt)
  have h : ComputableInPolyTime (fun c : ℕ =>
      if decide (c - c.sqrt * c.sqrt < c.sqrt) then (c - c.sqrt * c.sqrt, c.sqrt)
      else (c.sqrt, c - c.sqrt * c.sqrt - c.sqrt)) encNat (encPair encNat encNat) :=
    (binary_lt' hs binary_sqrt).ite' (hs.prod binary_sqrt)
      (binary_sqrt.prod (binary_sub' hs binary_sqrt))
  refine h.of_enc_eq fun c => ?_
  simp only [Nat.unpair, decide_eq_true_eq]

theorem decInt : ComputableInPolyTime Proof.decInt encNat encIntBin := by
  have h2 : ComputableInPolyTime (fun a : ℕ => a / 2) encNat encNat := binary_div' id' (const 2)
  have hz : ComputableInPolyTime (fun a : ℕ => ((a / 2 : ℕ) : ℤ)) encNat encIntBin :=
    intBin_natCast.comp h2
  have h : ComputableInPolyTime (fun a : ℕ =>
      if decide (a % 2 = 0) then ((a / 2 : ℕ) : ℤ) else -((a / 2 : ℕ) : ℤ) - 1)
      encNat encIntBin := by
    have hc : ComputableInPolyTime (fun a : ℕ => decide (a % 2 = 0)) encNat encBool := by
      have hm : ComputableInPolyTime (fun a : ℕ => a % 2) encNat encNat := binary_mod' id' (const 2)
      have := binary_le' hm (const 0)
      refine this.of_enc_eq fun a => ?_
      simp
    exact hc.ite' hz (intBin_sub' (intBin_neg.comp hz) (const 1))
  refine h.of_enc_eq fun a => ?_
  simp only [Proof.decInt, decide_eq_true_eq]

theorem decodeRat : ComputableInPolyTime Proof.decodeRat encNat encRat := by
  unfold Proof.decodeRat
  exact rat_divInt' (decInt.comp (fst' binary_unpair))
    (intBin_natCast.comp (snd' binary_unpair))

end ComputableInPolyTime

end Proof
