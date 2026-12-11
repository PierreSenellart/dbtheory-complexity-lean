import Proof.Mem.Proj
set_option linter.unusedSectionVars false

open Turing.MultiTapeTM Problem

namespace Mem

open ComputableInPolyTime

abbrev encFact : Fact ↪ List Bool := encPair encNat (encList (encList encNat))
abbrev encOF : Option Fact ↪ List Bool := encOption encFact
abbrev encGoal : Goal ↪ List Bool := encPair encUnary (encPair encOF encOF)
abbrev encPlay : Play ↪ List Bool := encPair (encOption encBool) encGoal

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem polyTime_num {W k : γ → ℕ} {x : γ → List Bool}
    (hW : ComputableInPolyTime W encIn encUnary) (hx : ComputableInPolyTime x encIn (encList encBool))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => num (W a) (x a) (k a)) encIn encUnary := by
  unfold num
  fun_prop

@[fun_prop]
theorem polyTime_nums {W L : γ → ℕ} {x : γ → List Bool}
    (hW : ComputableInPolyTime W encIn encUnary) (hL : ComputableInPolyTime L encIn encUnary)
    (hx : ComputableInPolyTime x encIn (encList encBool)) :
    ComputableInPolyTime (fun a => nums (W a) (L a) (x a)) encIn (encList encUnary) := by
  unfold nums
  fun_prop

@[fun_prop]
theorem polyTime_fac {w : γ → Word} {i l : γ → ℕ}
    (hw : ComputableInPolyTime w encIn (encList encNat)) (hi : ComputableInPolyTime i encIn encUnary)
    (hl : ComputableInPolyTime l encIn encUnary) :
    ComputableInPolyTime (fun a => fac (w a) (i a) (l a)) encIn (encList encNat) := by
  unfold fac
  fun_prop

@[fun_prop]
theorem polyTime_substV {w : γ → Word} {u : γ → ℕ} {bv ns : γ → List ℕ} {v : γ → ℕ}
    (hw : ComputableInPolyTime w encIn (encList encNat)) (hu : ComputableInPolyTime u encIn encNat)
    (hbv : ComputableInPolyTime bv encIn (encList encNat))
    (hns : ComputableInPolyTime ns encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => substV (w a) (u a) (bv a) (ns a) (v a)) encIn
      (encList encNat) := by
  unfold substV
  fun_prop


instance : Inhabited Fact := ⟨(0, [])⟩

@[fun_prop]
theorem polyTime_symImg {w : γ → Word} {u : γ → ℕ} {bv ns : γ → List ℕ} {s : γ → Sym}
    (hw : ComputableInPolyTime w encIn (encList encNat)) (hu : ComputableInPolyTime u encIn encNat)
    (hbv : ComputableInPolyTime bv encIn (encList encNat))
    (hns : ComputableInPolyTime ns encIn (encList encUnary))
    (hs : ComputableInPolyTime s encIn Spec.encSym) :
    ComputableInPolyTime (fun a => symImg (w a) (u a) (bv a) (ns a) (s a)) encIn
      (encList encNat) := by
  unfold symImg
  refine polyTime_sumElim (polyTime_symView hs) ?_ ?_
  · exact cons' (snd _ _) (const [])
  · exact polyTime_substV (hw.comp (fst _ _)) (hu.comp (fst _ _)) (hbv.comp (fst _ _))
      (hns.comp (fst _ _)) (snd _ _)

@[fun_prop]
theorem polyTime_applyS {w : γ → Word} {u : γ → ℕ} {bv ns : γ → List ℕ} {α : γ → Pattern}
    (hw : ComputableInPolyTime w encIn (encList encNat)) (hu : ComputableInPolyTime u encIn encNat)
    (hbv : ComputableInPolyTime bv encIn (encList encNat))
    (hns : ComputableInPolyTime ns encIn (encList encUnary))
    (hα : ComputableInPolyTime α encIn (encList Spec.encSym)) :
    ComputableInPolyTime (fun a => applyS (w a) (u a) (bv a) (ns a) (α a)) encIn
      (encList encNat) := by
  unfold applyS
  exact flatMapWithInput hα (polyTime_symImg (hw.comp (fst _ _)) (hu.comp (fst _ _))
    (hbv.comp (fst _ _)) (hns.comp (fst _ _)) (snd _ _))

@[fun_prop]
theorem polyTime_eqOk {w : γ → Word} {u : γ → ℕ} {bv ns : γ → List ℕ} {at' : γ → Atom}
    (hw : ComputableInPolyTime w encIn (encList encNat)) (hu : ComputableInPolyTime u encIn encNat)
    (hbv : ComputableInPolyTime bv encIn (encList encNat))
    (hns : ComputableInPolyTime ns encIn (encList encUnary))
    (ha : ComputableInPolyTime at' encIn Spec.encAtom) :
    ComputableInPolyTime (fun a => eqOk (w a) (u a) (bv a) (ns a) (at' a)) encIn encBool := by
  unfold eqOk
  refine polyTime_sumElim (polyTime_atomView ha) ?_ (const true)
  exact decide_eq' (polyTime_substV (hw.comp (fst _ _)) (hu.comp (fst _ _)) (hbv.comp (fst _ _))
      (hns.comp (fst _ _)) ((fst _ _).comp (snd _ _)))
    (polyTime_applyS (hw.comp (fst _ _)) (hu.comp (fst _ _)) (hbv.comp (fst _ _))
      (hns.comp (fst _ _)) ((snd _ _).comp (snd _ _)))

@[fun_prop]
theorem polyTime_relFact {w : γ → Word} {u : γ → ℕ} {bv ns : γ → List ℕ} {at' : γ → Atom}
    (hw : ComputableInPolyTime w encIn (encList encNat)) (hu : ComputableInPolyTime u encIn encNat)
    (hbv : ComputableInPolyTime bv encIn (encList encNat))
    (hns : ComputableInPolyTime ns encIn (encList encUnary))
    (ha : ComputableInPolyTime at' encIn Spec.encAtom) :
    ComputableInPolyTime (fun a => relFact (w a) (u a) (bv a) (ns a) (at' a)) encIn
      (encList encFact) := by
  unfold relFact
  refine polyTime_sumElim (polyTime_atomView ha) (const []) ?_
  refine cons' (((fst _ _).comp (snd _ _)).prod
    (mapWithInput ((snd _ _).comp (snd _ _)) ?_)) (const [])
  exact polyTime_substV (hw.comp ((fst _ _).comp (fst _ _))) (hu.comp ((fst _ _).comp (fst _ _)))
    (hbv.comp ((fst _ _).comp (fst _ _))) (hns.comp ((fst _ _).comp (fst _ _))) (snd _ _)

@[fun_prop]
theorem polyTime_sideFacts {w : γ → Word} {u : γ → ℕ} {bv ns : γ → List ℕ}
    {body : γ → List Atom} {d : γ → ℕ}
    (hw : ComputableInPolyTime w encIn (encList encNat)) (hu : ComputableInPolyTime u encIn encNat)
    (hbv : ComputableInPolyTime bv encIn (encList encNat))
    (hns : ComputableInPolyTime ns encIn (encList encUnary))
    (hbody : ComputableInPolyTime body encIn (encList Spec.encAtom))
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun a => sideFacts (w a) (u a) (bv a) (ns a) (body a) (d a)) encIn
      (encList encFact) := by
  unfold sideFacts
  refine flatMapWithInput ((zipIdx _).comp hbody) ?_
  refine ite_decide ?_ (const []) (polyTime_relFact (hw.comp (fst _ _)) (hu.comp (fst _ _))
    (hbv.comp (fst _ _)) (hns.comp (fst _ _)) ((fst _ _).comp (snd _ _)))
  exact decide_eq' ((snd _ _).comp (snd _ _)) (hd.comp (fst _ _))


@[fun_prop]
theorem polyTime_desigOk {w : γ → Word} {u : γ → ℕ} {bv ns : γ → List ℕ}
    {body : γ → List Atom} {d : γ → ℕ} {G : γ → Option Fact}
    (hw : ComputableInPolyTime w encIn (encList encNat)) (hu : ComputableInPolyTime u encIn encNat)
    (hbv : ComputableInPolyTime bv encIn (encList encNat))
    (hns : ComputableInPolyTime ns encIn (encList encUnary))
    (hbody : ComputableInPolyTime body encIn (encList Spec.encAtom))
    (hd : ComputableInPolyTime d encIn encUnary) (hG : ComputableInPolyTime G encIn encOF) :
    ComputableInPolyTime (fun a => desigOk (w a) (u a) (bv a) (ns a) (body a) (d a) (G a)) encIn
      encBool := by
  unfold desigOk
  refine optionElimWithInput hG ?_ ?_
  · exact unary_le' ((length_list _).comp hbody) hd
  · refine decide_eq' (polyTime_relFact (hw.comp (fst _ _)) (hu.comp (fst _ _))
      (hbv.comp (fst _ _)) (hns.comp (fst _ _))
      (listGetDWithInput (hbody.comp (fst _ _)) (hd.comp (fst _ _)) dfltAtom)) ?_
    exact cons' (snd _ _) (const [])

section Moves

variable {n : γ → ℕ} {I : γ → Instance} {x : γ → List Bool}

@[fun_prop]
theorem polyTime_width {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => width (n a)) encIn encUnary := by
  unfold width; fun_prop

@[fun_prop]
theorem polyTime_slots {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => slots (n a)) encIn encUnary := by
  unfold slots; fun_prop

@[fun_prop]
theorem polyTime_blockLen {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => blockLen (n a)) encIn encUnary := by
  unfold blockLen; fun_prop

@[fun_prop]
theorem polyTime_levels {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => levels (n a)) encIn encUnary := by
  unfold levels; fun_prop

@[fun_prop]
theorem polyTime_fuel {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => fuel (n a)) encIn encUnary := by
  unfold fuel; fun_prop

variable (hn : ComputableInPolyTime n encIn encUnary) (hI : ComputableInPolyTime I encIn Spec.enc)
  (hx : ComputableInPolyTime x encIn (encList encBool))
include hn hI hx

theorem polyTime_moveNums :
    ComputableInPolyTime (fun a => nums (width (n a)) (slots (n a)) (x a)) encIn
      (encList encUnary) := by
  fun_prop

theorem polyTime_moveRule :
    ComputableInPolyTime (fun a => moveRule (n a) (I a) (x a)) encIn Spec.encRule := by
  unfold moveRule
  exact listGetDWithInput (polyTime_rules (polyTime_program hI))
    (listGetDWithInput (polyTime_moveNums hn hI hx) (const 0) 0) dfltRule

theorem polyTime_moveDesig :
    ComputableInPolyTime (fun a => moveDesig (n a) (x a)) encIn encUnary :=
  listGetDWithInput (polyTime_moveNums hn hI hx) (const 1) 0

theorem polyTime_moveVals :
    ComputableInPolyTime (fun a => moveVals (n a) (x a)) encIn (encList encUnary) := by
  unfold moveVals
  exact listDropWithInput (polyTime_moveNums hn hI hx) (const 2)

theorem polyTime_stepOk {f : γ → Fact} {G : γ → Option Fact}
    (hf : ComputableInPolyTime f encIn encFact) (hG : ComputableInPolyTime G encIn encOF) :
    ComputableInPolyTime (fun a => stepOk (n a) (I a) (f a) (G a) (x a)) encIn encBool := by
  have hr := polyTime_moveRule hn hI hx
  have hns := polyTime_moveNums hn hI hx
  have hv := polyTime_moveVals hn hI hx
  have hd := polyTime_moveDesig hn hI hx
  have hw := polyTime_word hI
  have hu := polyTime_univ (polyTime_program hI)
  have hbv := polyTime_bodyVars hr
  unfold stepOk
  refine bool_and' (bool_and' (bool_and' (bool_and' ?_ ?_) ?_) ?_) ?_
  · exact unary_lt' (listGetDWithInput hns (const 0) 0)
      ((length_list _).comp (polyTime_rules (polyTime_program hI)))
  · exact decide_eq' (polyTime_headRel hr) ((fst _ _).comp hf)
  · refine decide_eq' (mapWithInput (polyTime_headArgs hr) ?_) ((snd _ _).comp hf)
    exact polyTime_substV (hw.comp (fst _ _)) (hu.comp (fst _ _)) (hbv.comp (fst _ _))
      (hv.comp (fst _ _)) (snd _ _)
  · refine allWithInput (polyTime_body hr) ?_
    exact polyTime_eqOk (hw.comp (fst _ _)) (hu.comp (fst _ _)) (hbv.comp (fst _ _))
      (hv.comp (fst _ _)) (snd _ _)
  · exact polyTime_desigOk hw hu hbv hv (polyTime_body hr) hd hG

theorem polyTime_stepSide :
    ComputableInPolyTime (fun a => stepSide (n a) (I a) (x a)) encIn (encList encFact) := by
  have hr := polyTime_moveRule hn hI hx
  unfold stepSide
  exact polyTime_sideFacts (polyTime_word hI) (polyTime_univ (polyTime_program hI))
    (polyTime_bodyVars hr) (polyTime_moveVals hn hI hx) (polyTime_body hr)
    (polyTime_moveDesig hn hI hx)

theorem polyTime_decodeFact :
    ComputableInPolyTime (fun a => decodeFact (n a) (I a) (x a)) encIn encOF := by
  have hr := polyTime_moveRule hn hI hx
  have hns := polyTime_moveNums hn hI hx
  have hw := polyTime_word hI
  unfold decodeFact
  refine ite_decide (unary_lt' (listGetDWithInput hns (const 0) 0)
      ((length_list _).comp (polyTime_rules (polyTime_program hI)))) ?_ (const none)
  refine (optionSome encFact).comp ((polyTime_headRel hr).prod ?_)
  unfold factArgs
  refine mapWithInput (range.comp ((length_list _).comp (polyTime_headArgs hr))) ?_
  exact polyTime_fac (hw.comp (fst _ _))
    (listGetDWithInput (hns.comp (fst _ _)) (by fun_prop) 0)
    (listGetDWithInput (hns.comp (fst _ _)) (by fun_prop) 0)

theorem polyTime_next {g : γ → Goal} {y : γ → List Bool}
    (hg : ComputableInPolyTime g encIn encGoal) (hy : ComputableInPolyTime y encIn (encList encBool)) :
    ComputableInPolyTime (fun a => next (n a) (I a) (g a) (x a) (y a)) encIn encPlay := by
  unfold next
  have hk : ComputableInPolyTime (fun a => (g a).1) encIn encUnary := (fst _ _).comp hg
  have hF : ComputableInPolyTime (fun a => (g a).2.1) encIn encOF := (fst _ _).comp ((snd _ _).comp hg)
  have hG : ComputableInPolyTime (fun a => (g a).2.2) encIn encOF := (snd _ _).comp ((snd _ _).comp hg)
  have hdec := polyTime_decodeFact hn hI hx
  refine ite_decide (decide_eq' hk (const 0)) ?_ ?_
  · refine ite_decide (decide_eq' hF hG) ((const (some true)).prod hg) ?_
    refine optionElimWithInput hF ((const (some false)).prod hg) ?_
    have hn' := hn.comp (fst encIn encFact)
    have hI' := hI.comp (fst encIn encFact)
    have hx' := hx.comp (fst encIn encFact)
    have hg' := hg.comp (fst encIn encFact)
    have hside := polyTime_stepSide hn' hI' hx'
    refine ite' (polyTime_stepOk hn' hI' hx' (snd _ _) (hG.comp (fst _ _))) ?_
      ((const (some false)).prod hg')
    have hs : ComputableInPolyTime (fun p : γ × Fact => num (width (n p.1)) (y p.1) 0)
        (encPair encIn encFact) encUnary :=
      polyTime_num (polyTime_width hn') (hy.comp (fst _ _)) (const 0)
    refine ite_decide (unary_lt' hs ((length_list _).comp hside)) ?_ ((const (some true)).prod hg')
    refine (const none).prod ((polyTime_levels hn').prod
      (((optionSome encFact).comp (listGetDWithInput hside hs (0, []))).prod (const none)))
  · refine ite' ((headD (encA := encBool) (encL := encList encBool) false).comp hy) ?_ ?_
    · exact (const none).prod ((unary_sub.comp (hk.prod (const 1))).prod (hdec.prod hG))
    · exact (const none).prod ((unary_sub.comp (hk.prod (const 1))).prod (hF.prod hdec))

end Moves

end Mem
