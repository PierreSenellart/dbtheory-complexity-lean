import Proof.Formula
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-! # The post-processing is computable in polynomial time -/

namespace Proof

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity

theorem sgn_pt : ComputableInPolyTime sgn encUnary encIntBin := by
  unfold sgn
  fun_prop

theorem postU_pt : ComputableInPolyTime (fun q : List ℕ × ℕ => postU q.1 q.2)
    (encPair (encList encNat) encUnary) encIntBin := by
  have hs := sgn_pt
  have hq1 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) (encPair (encPair (encList encNat) encUnary) encUnary) (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hq2 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) (encPair (encPair (encList encNat) encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) (encPair (encPair (encList encNat) encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have h1 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => sgn (p.1.2 - p.2)) (encPair (encPair (encList encNat) encUnary) encUnary) encIntBin := by
    have : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2 - p.2) (encPair (encPair (encList encNat) encUnary) encUnary) encUnary := by
      fun_prop
    exact hs.comp this
  have h2 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => ((p.1.2.choose p.2 : ℕ) : ℤ))
      (encPair (encPair (encList encNat) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_choose' hq2 hM)
  have h3 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1.getD p.2 0) (encPair (encPair (encList encNat) encUnary) encUnary) encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) 0).comp (hq1.prod hM)
  have h4 : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2.factorial) (encPair (encPair (encList encNat) encUnary) encUnary) encNat :=
    ComputableInPolyTime.binary_factorial.comp hM
  have h5 : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => ((p.1.1.getD p.2 0 / p.2.factorial : ℕ) : ℤ)) (encPair (encPair (encList encNat) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_div' h3 h4)
  have hterm : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ =>
      sgn (p.1.2 - p.2) * (p.1.2.choose p.2 : ℤ) * ((p.1.1.getD p.2 0 / p.2.factorial : ℕ) : ℤ))
      (encPair (encPair (encList encNat) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_mul' h1 h2) h5
  have hrange : ComputableInPolyTime (fun q : List ℕ × ℕ => List.range (q.2 + 1))
      (encPair (encList encNat) encUnary) (encList encUnary) := by
    have : ComputableInPolyTime (fun q : List ℕ × ℕ => q.2 + 1)
        (encPair (encList encNat) encUnary) encUnary := by fun_prop
    exact ComputableInPolyTime.range.comp this
  have hmap := ComputableInPolyTime.mapWithInput (f := fun (q : List ℕ × ℕ) (M : ℕ) =>
    sgn (q.2 - M) * (q.2.choose M : ℤ) * ((q.1.getD M 0 / M.factorial : ℕ) : ℤ)) hrange hterm
  exact ComputableInPolyTime.intBin_sum.comp hmap

theorem postD_pt : ComputableInPolyTime (fun q : ℕ × List ℕ × ℕ => postD q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair (encList encNat) encUnary)) encIntBin := by
  have := sgn_pt
  have := postU_pt
  unfold postD
  fun_prop

theorem postI_pt : ComputableInPolyTime (fun q : ℕ × List ℕ × ℕ => postI q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair (encList encNat) encUnary)) encNat := by
  have := postD_pt
  unfold postI
  fun_prop

theorem postT_pt : ComputableInPolyTime (fun q : ℕ × ℕ × List ℕ => postT q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair encUnary (encList encNat))) encIntBin := by
  have := sgn_pt
  have := postI_pt
  unfold postT
  fun_prop

theorem Lp_pt : ComputableInPolyTime Lp encCNF encUnary := by
  unfold Lp Kc
  fun_prop

theorem post_pt : ComputableInPolyTime post (encPair encCNF (encList encNat)) encNat := by
  have := postT_pt
  have := Lp_pt
  unfold post
  fun_prop

end Proof
