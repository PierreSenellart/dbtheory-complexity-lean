import Proof.NPCheck

/-! # The verifier runs in polynomial time -/
open Turing.MultiTapeTM ComputableInPolyTime
namespace Proof
variable (Q : Problem.Query)

theorem allMap {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} (f : γ → List α)
    (t : α → Bool) (hz : ComputableInPolyTime f encIn (encList encA))
    (hw : ComputableInPolyTime t encA encBool) :
    ComputableInPolyTime (fun x => (f x).all t) encIn encBool :=
  allWithInput (test := fun _ p => t p) hz (hw.comp (snd _ _))

theorem allMapWith {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} (f : γ → List α)
    (t : γ × α → Bool) (hz : ComputableInPolyTime f encIn (encList encA))
    (hw : ComputableInPolyTime t (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (f x).all (fun a => t (x, a))) encIn encBool :=
  allWithInput (test := fun x a => t (x, a)) hz hw

theorem filterMapWith {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    (f : γ → List α)
    (t : γ × α → Bool) (hz : ComputableInPolyTime f encIn (encList encA))
    (hw : ComputableInPolyTime t (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (f x).filter (fun a => t (x, a))) encIn (encList encA) :=
  filterWithInput (test := fun x a => t (x, a)) hz hw

theorem computableInPolyTime_checkDB :
    ComputableInPolyTime (checkDB Q) (encPair encRaw encWit) encBool := by
  have hDw : ComputableInPolyTime (fun x : Raw × Wit => x.1.1) (encPair encRaw encWit)
      (encList encBits) := (fst _ _).fst'
  have hDrw : ComputableInPolyTime (fun x : Raw × Wit => x.1.2.1) (encPair encRaw encWit)
      (encList encBits) := (fst _ _).snd'.fst'
  have hpD : ComputableInPolyTime (fun x : Raw × Wit => x.2.1) (encPair encRaw encWit)
      encLL := (snd _ _).fst'
  have hpDr : ComputableInPolyTime (fun x : Raw × Wit => x.2.2.1) (encPair encRaw encWit)
      encLL := (snd _ _).snd'.fst'
  have hw := computableInPolyTime_wfWord Q
  have h1 : ComputableInPolyTime (fun x : Raw × Wit => decide (x.2.1.length = x.1.1.length))
      (encPair encRaw encWit) encBool :=
    decide_eq' ((length_list _).comp' hpD) ((length_list _).comp' hDw)
  have h2 : ComputableInPolyTime
      (fun x : Raw × Wit => (x.1.1.zip x.2.1).all (fun p => wfWord Q p.1 p.2))
      (encPair encRaw encWit) encBool :=
    allMap (fun x : Raw × Wit => x.1.1.zip x.2.1) (fun p => wfWord Q p.1 p.2)
      ((zip _ _).comp' (prod hDw hpD)) hw
  have h3 : ComputableInPolyTime (fun x : Raw × Wit => decide (x.2.2.1.length = x.1.2.1.length))
      (encPair encRaw encWit) encBool :=
    decide_eq' ((length_list _).comp' hpDr) ((length_list _).comp' hDrw)
  have h4 : ComputableInPolyTime
      (fun x : Raw × Wit => (x.1.2.1.zip x.2.2.1).all (fun p => wfWord Q p.1 p.2))
      (encPair encRaw encWit) encBool :=
    allMap (fun x : Raw × Wit => x.1.2.1.zip x.2.2.1) (fun p => wfWord Q p.1 p.2)
      ((zip _ _).comp' (prod hDrw hpDr)) hw
  exact bool_and' (bool_and' h1 h2) (bool_and' h3 h4)

theorem computableInPolyTime_checkAsg :
    ComputableInPolyTime (checkAsg Q) (encPair encRaw encWit) encBool := by
  have hDw : ComputableInPolyTime (fun x : Raw × Wit => x.1.1) (encPair encRaw encWit)
      (encList encBits) := (fst _ _).fst'
  have hDrw : ComputableInPolyTime (fun x : Raw × Wit => x.1.2.1) (encPair encRaw encWit)
      (encList encBits) := (fst _ _).snd'.fst'
  have hθ : ComputableInPolyTime (fun x : Raw × Wit => x.1.2.2.1) (encPair encRaw encWit)
      encNat := (fst _ _).snd'.snd'.fst'
  have hτ : ComputableInPolyTime (fun x : Raw × Wit => x.1.2.2.2) (encPair encRaw encWit)
      encNat := (fst _ _).snd'.snd'.snd'
  have hWl : ComputableInPolyTime (fun x : Raw × Wit => x.2.2.2) (encPair encRaw encWit)
      encLL := (snd _ _).snd'.snd'
  have hn := computableInPolyTime_needed Q
  have h1 : ComputableInPolyTime (fun x : Raw × Wit => decide x.2.2.2.Nodup)
      (encPair encRaw encWit) encBool := decide_nodup hWl
  have h2 : ComputableInPolyTime
      (fun x : Raw × Wit => x.2.2.2.all (fun w => decide (w.length = (VL Q).length)))
      (encPair encRaw encWit) encBool :=
    allMap (fun x : Raw × Wit => x.2.2.2) (fun w => decide (w.length = (VL Q).length)) hWl
      (decide_eq' (length_list _) (const _))
  have hin : ComputableInPolyTime
      (fun p : (Raw × Wit) × List Bool => decide (p.2 ∈ p.1.1.1) || decide (p.2 ∈ p.1.1.2.1))
      (encPair (encPair encRaw encWit) encBits) encBool :=
    bool_or' (decide_mem (hDw.comp' (fst _ _)) (snd _ _))
      (decide_mem (hDrw.comp' (fst _ _)) (snd _ _))
  have h3' : ComputableInPolyTime
      (fun p : (Raw × Wit) × List ℕ =>
        (needed Q p.2).all (fun f => decide (f ∈ p.1.1.1) || decide (f ∈ p.1.1.2.1)))
      (encPair (encPair encRaw encWit) (encList encNat)) encBool :=
    allMapWith (fun p : (Raw × Wit) × List ℕ => needed Q p.2)
      (fun q : ((Raw × Wit) × List ℕ) × List Bool =>
        decide (q.2 ∈ q.1.1.1.1) || decide (q.2 ∈ q.1.1.1.2.1))
      (hn.comp' (snd _ _)) (hin.comp' (prod ((fst _ _).comp' (fst _ _)) (snd _ _)))
  have h3 : ComputableInPolyTime
      (fun x : Raw × Wit =>
        x.2.2.2.all (fun w => (needed Q w).all (fun f => decide (f ∈ x.1.1) || decide (f ∈ x.1.2.1))))
      (encPair encRaw encWit) encBool :=
    allMapWith (fun x : Raw × Wit => x.2.2.2)
      (fun p : (Raw × Wit) × List ℕ =>
        (needed Q p.2).all (fun f => decide (f ∈ p.1.1.1) || decide (f ∈ p.1.1.2.1))) hWl h3'
  have hfm : ComputableInPolyTime (fun x : Raw × Wit => x.2.2.2.flatMap (needed Q))
      (encPair encRaw encWit) (encList encBits) :=
    flatMapWithInput (f := fun _ w => needed Q w) hWl (hn.comp' (snd _ _))
  have hfilt : ComputableInPolyTime
      (fun x : Raw × Wit => (x.2.2.2.flatMap (needed Q)).filter (fun f => !decide (f ∈ x.1.1)))
      (encPair encRaw encWit) (encList encBits) :=
    filterMapWith (fun x : Raw × Wit => x.2.2.2.flatMap (needed Q))
      (fun p : (Raw × Wit) × List Bool => !decide (p.2 ∈ p.1.1.1)) hfm
      (bool_not.comp' (decide_mem (hDw.comp' (fst _ _)) (snd _ _)))
  have h4 : ComputableInPolyTime
      (fun x : Raw × Wit => decide ((sortDedupBits ((x.2.2.2.flatMap (needed Q)).filter
        (fun f => !decide (f ∈ x.1.1)))).length ≤ x.1.2.2.1))
      (encPair encRaw encWit) encBool :=
    binary_le' (length_list_binary' (computableInPolyTime_sortDedupBits.comp' hfilt)) hθ
  have h5 : ComputableInPolyTime (fun x : Raw × Wit => decide (x.1.2.2.2 ≤ x.2.2.2.length))
      (encPair encRaw encWit) encBool :=
    binary_le' hτ (length_list_binary' hWl)
  exact bool_and' (bool_and' h1 h2) (bool_and' h3 (bool_and' h4 h5))

theorem computableInPolyTime_checkRaw :
    ComputableInPolyTime (checkRaw Q) (encPair encRaw encWit) encBool :=
  bool_and' (computableInPolyTime_checkDB Q) (computableInPolyTime_checkAsg Q)

end Proof
