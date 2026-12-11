import Proof.UpRest

/-!
# Upper bound, part 7: the checks are computable in polynomial time
-/

namespace Problem.Up

open Turing.MultiTapeTM ComputableInPolyTime

abbrev encMap : Map ↪ List Bool := encList (encPair encNat encNat)

theorem lk_pt : ComputableInPolyTime (fun x : Map × ℕ => lk x.1 x.2) (encPair encMap encNat)
    encNat := by
  unfold lk
  fun_prop

theorem renR_pt : ComputableInPolyTime (fun x : Map × RA => renR x.1 x.2) (encPair encMap encRA)
    encRA := by
  unfold renR
  have := lk_pt
  fun_prop

abbrev encHomIn := encPair encMap (encPair (encList encNat) (encPair (encList encRA)
  (encPair (encList encNat) (encList encRA))))

theorem homR_pt : ComputableInPolyTime
    (fun x : Map × List ℕ × List RA × List ℕ × List RA => homR x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encHomIn encBool := by
  unfold homR
  have := lk_pt
  have := renR_pt
  fun_prop

theorem adomR_pt : ComputableInPolyTime adomR (encList encRA) (encList encNat) := by
  unfold adomR
  fun_prop

theorem surjR_pt : ComputableInPolyTime (fun x : Map × List RA => surjR x.1 x.2)
    (encPair encMap (encList encRA)) encBool := by
  unfold surjR
  have := lk_pt
  have := adomR_pt
  fun_prop

theorem coreR_pt : ComputableInPolyTime (fun x : Map × List ℕ × List RA => coreR x.1 x.2.1 x.2.2)
    (encPair encMap (encPair (encList encNat) (encList encRA))) encBool := by
  unfold coreR
  have := homR_pt
  have := surjR_pt
  fun_prop

theorem dd_pt : ComputableInPolyTime (fun l : List RA => dd l) (encList encRA) (encList encRA) := by
  unfold dd
  fun_prop

theorem symOccR_pt : ComputableInPolyTime (fun x : RawInst × RA => symOccR x.1 x.2)
    (encPair encRawInst encRA) encBool := by
  unfold symOccR
  fun_prop

theorem isCQR_pt : ComputableInPolyTime (fun x : ℕ × List ℕ × List RA => isCQR x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encNat) (encList encRA))) encBool := by
  unfold isCQR
  have hnd : ComputableInPolyTime (fun x : ℕ × List ℕ × List RA => decide x.2.1.Nodup)
      (encPair encUnary (encPair (encList encNat) (encList encRA))) encBool :=
    decide_nodup (encA := encNat) (by fun_prop)
  fun_prop

theorem inLangR_pt : ComputableInPolyTime
    (fun x : RawInst × List ℕ × List RA => inLangR x.1 x.2.1 x.2.2)
    (encPair encRawInst (encPair (encList encNat) (encList encRA))) encBool := by
  unfold inLangR
  have := isCQR_pt
  have := symOccR_pt
  fun_prop

theorem wfR_pt : ComputableInPolyTime wfR encRawInst encBool := by
  unfold wfR
  have := isCQR_pt
  fun_prop

theorem baseR_pt : ComputableInPolyTime baseR encRawInst encBool := by
  unfold baseR
  have := wfR_pt
  have := inLangR_pt
  fun_prop

abbrev encCert1 : Cert1 ↪ List Bool :=
  encPair (encList encRA) (encPair (encList encRA) (encPair (encList encRA)
    (encPair encMap (encPair encMap (encList encMap)))))

abbrev encCert2 : Cert2 ↪ List Bool :=
  encPair encMap (encPair encMap (encPair encMap (encPair encUnary (encPair encMap encMap))))

theorem c1R_pt : ComputableInPolyTime (fun x : RawInst × Cert1 => c1R x.1 x.2)
    (encPair encRawInst encCert1) encBool := by
  unfold c1R
  have := inLangR_pt
  have := homR_pt
  fun_prop

theorem validR_pt : ComputableInPolyTime (fun x : RawInst × Map => validR x.1 x.2)
    (encPair encRawInst encMap) encBool := by
  unfold validR
  have h1 : ComputableInPolyTime (fun x : RawInst × Map => decide (x.2.map Prod.fst).Nodup)
      (encPair encRawInst encMap) encBool := decide_nodup (encA := encNat) (by fun_prop)
  have h2 : ComputableInPolyTime (fun x : RawInst × Map => decide (x.2.map Prod.snd).Nodup)
      (encPair encRawInst encMap) encBool := decide_nodup (encA := encNat) (by fun_prop)
  fun_prop

theorem sdR_pt : ComputableInPolyTime (fun x : List RA × List RA => sdR x.1 x.2)
    (encPair (encList encRA) (encList encRA)) encUnary := by
  unfold sdR
  have := dd_pt
  fun_prop

theorem cntR_pt : ComputableInPolyTime (fun x : Map × List RA × List RA => cntR x.1 x.2.1 x.2.2)
    (encPair encMap (encPair (encList encRA) (encList encRA))) encUnary := by
  unfold cntR
  have := dd_pt
  have := renR_pt
  fun_prop

theorem negAt_pt : ComputableInPolyTime (fun x : RawInst × ℕ => negAt x.1 x.2)
    (encPair encRawInst encUnary) encRawEx := by
  unfold negAt
  fun_prop

theorem c2R_pt : ComputableInPolyTime (fun x : (RawInst × Cert1) × Cert2 => c2R x.1.1 x.1.2 x.2)
    (encPair (encPair encRawInst encCert1) encCert2) encBool := by
  unfold c2R
  have := coreR_pt
  have := homR_pt
  have := negAt_pt
  have := validR_pt
  have := sdR_pt
  have := cntR_pt
  have := dd_pt
  fun_prop

theorem checkC_pt : ComputableInPolyTime (fun x : (RawInst × Cert1) × Cert2 =>
    checkC x.1.1 x.1.2 x.2) (encPair (encPair encRawInst encCert1) encCert2) encBool := by
  unfold checkC
  have := baseR_pt
  have := c1R_pt
  have := c2R_pt
  fun_prop

theorem checkN_pt : ComputableInPolyTime (fun x : (RawInst × (ℕ × Map)) × ℕ =>
    checkN x.1.1 x.1.2 x.2)
    (encPair (encPair encRawInst (encPair encUnary encMap)) encUnary) encBool := by
  unfold checkN
  have := homR_pt
  have := negAt_pt
  fun_prop

theorem posAt_pt : ComputableInPolyTime (fun x : RawInst × ℕ => posAt x.1 x.2)
    (encPair encRawInst encUnary) encRawEx := by
  unfold posAt
  fun_prop

theorem checkP_pt : ComputableInPolyTime (fun x : (RawInst × ℕ) × Map => checkP x.1.1 x.1.2 x.2)
    (encPair (encPair encRawInst encUnary) encMap) encBool := by
  unfold checkP
  have := homR_pt
  have := posAt_pt
  fun_prop

end Problem.Up
