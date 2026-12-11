import Proof.VerPoly1

/-!
# Decoding and encoding nodes in polynomial time
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard Cslib.BitString

abbrev encIW : Instance × List Bool ↪ List Bool := encPair encInstance encBits

theorem p_decodeW : ComputableInPolyTime (fun p : Instance × List Bool => decodeW p.1 p.2)
    encIW (encList encNat) := by
  unfold decodeW
  have hF : ComputableInPolyTime (fun p : Instance × List Bool => List.range (nF p.1)) encIW
      (encList encUnary) := ComputableInPolyTime.range.comp (p_nF.comp (ComputableInPolyTime.fst _ _))
  have hw : ComputableInPolyTime (fun q : (Instance × List Bool) × ℕ => q.1.2)
      (encPair encIW encUnary) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime (fun q : (Instance × List Bool) × ℕ => gB q.1.1)
      (encPair encIW encUnary) encUnary :=
    p_gB.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hf : ComputableInPolyTime (fun q : (Instance × List Bool) × ℕ => q.2)
      (encPair encIW encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hdrop := ComputableInPolyTime.bitsDropWithInput hw (ComputableInPolyTime.unary_mul' hf hB)
  have htake := ComputableInPolyTime.bitsTakeWithInput hdrop hB
  have hval : ComputableInPolyTime (fun q : (Instance × List Bool) × ℕ =>
      binaryValue ((q.1.2.drop (q.2 * gB q.1.1)).take (gB q.1.1))) (encPair encIW encUnary)
      encNat := ComputableInPolyTime.bitsBinaryValue.comp htake
  exact ComputableInPolyTime.mapWithInput
    (f := fun p f => binaryValue ((p.2.drop (f * gB p.1)).take (gB p.1))) hF hval

theorem p_nstart : ComputableInPolyTime nstart encInstance (encList encNat) := by
  unfold nstart
  have := p_nF
  fun_prop

theorem p_nacc : ComputableInPolyTime nacc encInstance (encList encNat) := by
  unfold nacc
  have := p_nF
  fun_prop

theorem p_encodeField : ComputableInPolyTime (fun p : Instance × ℕ => encodeField (gB p.1) p.2)
    (encPair encInstance encNat) (encList encBool) := by
  unfold encodeField
  have hB : ComputableInPolyTime (fun p : Instance × ℕ => gB p.1) (encPair encInstance encNat)
      encUnary := p_gB.comp (ComputableInPolyTime.fst _ _)
  have hbits : ComputableInPolyTime (fun p : Instance × ℕ => p.2.bits)
      (encPair encInstance encNat) encBits :=
    (ComputableInPolyTime.snd encInstance encNat).of_enc_eq fun _ => rfl
  have hsize : ComputableInPolyTime (fun p : Instance × ℕ => p.2.size)
      (encPair encInstance encNat) encUnary :=
    (ComputableInPolyTime.length_bits_comp hbits).of_enc_eq fun p => by
      rw [Nat.size_eq_bits_len]
  have hrep : ComputableInPolyTime (fun p : Instance × ℕ =>
      List.replicate (gB p.1 - p.2.size) false) (encPair encInstance encNat) (encList encBool) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.unary_sub' hB hsize)
      (ComputableInPolyTime.const _)
  have hrev : ComputableInPolyTime (fun p : Instance × ℕ => p.2.bits.reverse)
      (encPair encInstance encNat) (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.bitsReverseWithInput hbits)
  exact (ComputableInPolyTime.listAppend encBool).comp (hrep.prod hrev)

theorem p_encodeW_bits {f : Instance → List ℕ}
    (hf : ComputableInPolyTime f encInstance (encList encNat)) :
    ComputableInPolyTime (fun T => encodeW T (f T)) encInstance encBits := by
  unfold encodeW
  have := ComputableInPolyTime.flatMapWithInput (f := fun T n => encodeField (gB T) n) hf
    p_encodeField
  exact (bits_encList_polyTime encBool).2.comp this

theorem p_startW : ComputableInPolyTime startW encInstance encBits :=
  p_encodeW_bits p_nstart

theorem p_accW : ComputableInPolyTime accW encInstance encBits :=
  p_encodeW_bits p_nacc

end Memb
