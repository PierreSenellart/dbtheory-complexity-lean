import Proof.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-! Decoding the rational number from its code `Problem.encodeRat`. -/

namespace Proof

open Turing.MultiTapeTM

/-- The inverse of `Problem.encodeInt`. -/
def decInt (a : ℕ) : ℤ := if a % 2 = 0 then ((a / 2 : ℕ) : ℤ) else -((a / 2 : ℕ) : ℤ) - 1

/-- `Nat.unpair`, written with the operations of the machine library. -/
def unpair' (v : ℕ) : ℕ × ℕ :=
  if v - Nat.sqrt v * Nat.sqrt v < Nat.sqrt v then (v - Nat.sqrt v * Nat.sqrt v, Nat.sqrt v)
  else (Nat.sqrt v, v - Nat.sqrt v * Nat.sqrt v - Nat.sqrt v)

lemma unpair'_eq (v : ℕ) : unpair' v = Nat.unpair v := rfl

/-- The inverse of `Problem.encodeRat`. -/
def decodeRat (v : ℕ) : ℚ := Rat.divInt (decInt (unpair' v).1) ((unpair' v).2 : ℤ)

lemma decInt_encodeInt (z : ℤ) : decInt (Problem.encodeInt z) = z := by
  cases z with
  | ofNat n => simp [Problem.encodeInt, decInt]
  | negSucc n =>
    simp only [Problem.encodeInt, decInt]
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp only [h1, h2, one_ne_zero, if_false, Int.negSucc_eq]; ring

lemma decodeRat_encodeRat (q : ℚ) : decodeRat (Problem.encodeRat q) = q := by
  simp only [decodeRat, unpair'_eq, Problem.encodeRat, Nat.unpair_pair, decInt_encodeInt]
  exact Rat.num_divInt_den q

open ComputableInPolyTime in
theorem unpair'_polyTime : ComputableInPolyTime unpair' encNat (encPair encNat encNat) := by
  have hs : ComputableInPolyTime Nat.sqrt encNat encNat := binary_sqrt
  have hss : ComputableInPolyTime (fun v => v - Nat.sqrt v * Nat.sqrt v) encNat encNat :=
    binary_sub' id' (binary_mul' hs hs)
  have hc : ComputableInPolyTime (fun v => decide (v - Nat.sqrt v * Nat.sqrt v < Nat.sqrt v))
      encNat encBool := binary_lt' hss hs
  have h := hc.ite' (hss.prod hs) (hs.prod (binary_sub' hss hs))
  refine h.of_enc_eq fun v => ?_
  simp only [unpair', decide_eq_true_eq]

open ComputableInPolyTime in
theorem decInt_polyTime : ComputableInPolyTime decInt encNat encIntBin := by
  have hmod : ComputableInPolyTime (fun a : ℕ => a % 2) encNat encNat := binary_mod' id' (const 2)
  have hc : ComputableInPolyTime (fun a : ℕ => decide (a % 2 < 1)) encNat encBool :=
    binary_lt' hmod (const 1)
  have hd : ComputableInPolyTime (fun a : ℕ => ((a / 2 : ℕ) : ℤ)) encNat encIntBin :=
    intBin_natCast.comp (binary_div' id' (const 2))
  have hn : ComputableInPolyTime (fun a : ℕ => -((a / 2 : ℕ) : ℤ) - 1) encNat encIntBin :=
    intBin_sub' (intBin_neg.comp hd) (const 1)
  refine (hc.ite' hd hn).of_enc_eq fun a => ?_
  simp only [decInt, Nat.lt_one_iff, decide_eq_true_eq]

open ComputableInPolyTime in
theorem decodeRat_polyTime : ComputableInPolyTime decodeRat encNat encRat := by
  have h1 := decInt_polyTime.comp ((fst encNat encNat).comp unpair'_polyTime)
  have h2 := intBin_natCast.comp ((snd encNat encNat).comp unpair'_polyTime)
  exact rat_divInt' h1 h2

end Proof
