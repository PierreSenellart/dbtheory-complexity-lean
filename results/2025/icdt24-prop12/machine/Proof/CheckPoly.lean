import Proof.CheckFn

/-!
# Polynomial-time certificate of the verifier
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

theorem wfB_polyTime : ComputableInPolyTime wfB (encList encPTok) encBool := by
  unfold wfB; fun_prop
theorem canonAll_polyTime : ComputableInPolyTime canonAll (encList encPTok) encBool := by
  unfold canonAll
  have := canonB_polyTime
  fun_prop
theorem headVarsB_polyTime : ComputableInPolyTime (fun p : List PTok × List PTok => headVarsB p.1 p.2)
    (encPair (encList encPTok) (encList encPTok)) encBool := by
  unfold headVarsB
  have := isVarB_polyTime
  fun_prop
theorem entriesValid_polyTime : ComputableInPolyTime entriesValid (encList encE) encBool := by
  unfold entriesValid
  have h1 : ComputableInPolyTime (fun q : Entry × List TTok => validA (q.2.map Prod.snd))
      (encPair encE (encList encTTok)) encBool :=
    validA_polyTime' (by fun_prop)
  have h2 : ComputableInPolyTime (fun e : Entry => e.2.all fun L => validA (L.map Prod.snd))
      encE encBool :=
    ComputableInPolyTime.allWithInput (test := fun (_ : Entry) (L : List TTok) => validA (L.map Prod.snd))
      (by fun_prop) h1
  have h3 : ComputableInPolyTime (fun q : List Entry × Entry => q.2.2.all fun L => validA (L.map Prod.snd))
      (encPair (encList encE) encE) encBool := by
    have h := ComputableInPolyTime.comp h2 (ComputableInPolyTime.snd (encList encE) encE)
    exact h
  exact ComputableInPolyTime.allWithInput (test := fun (_ : List Entry) (e : Entry) => e.2.all fun L => validA (L.map Prod.snd))
    ComputableInPolyTime.id' h3
theorem rootIntB_polyTime : ComputableInPolyTime rootIntB (encList encPTok) encBool := by
  unfold rootIntB
  have := isIntB_polyTime
  fun_prop

theorem validMap_polyTime {α : Type} {e : α ↪ List Bool} :
    ComputableInPolyTime (fun L : List (α × ℕ) => validA (L.map Prod.snd)) (encList (encPair e encNat)) encBool :=
  validA_polyTime' (by fun_prop)

theorem syntaxB_polyTime : ComputableInPolyTime syntaxB encX encBool := by
  unfold syntaxB
  have v1 := validMap_polyTime (e := encBits)
  have v2 := validMap_polyTime (e := encNat)
  have hS : ComputableInPolyTime (fun x : X => x.1) encX (encList encPTok) := by fun_prop
  have hS' : ComputableInPolyTime (fun x : X => x.2.1) encX (encList encPTok) := by fun_prop
  have hT : ComputableInPolyTime (fun x : X => x.2.2.1) encX (encList encTTok) := by fun_prop
  have hT' : ComputableInPolyTime (fun x : X => x.2.2.2) encX (encList encTTok) := by fun_prop
  have a1 : ComputableInPolyTime (fun x : X => validA (x.1.map Prod.snd)) encX encBool := by
    have h := ComputableInPolyTime.comp v1 hS; exact h
  have a2 : ComputableInPolyTime (fun x : X => validA (x.2.1.map Prod.snd)) encX encBool := by
    have h := ComputableInPolyTime.comp v1 hS'; exact h
  have a3 : ComputableInPolyTime (fun x : X => validA (x.2.2.1.map Prod.snd)) encX encBool := by
    have h := ComputableInPolyTime.comp v2 hT; exact h
  have a4 : ComputableInPolyTime (fun x : X => validA (x.2.2.2.map Prod.snd)) encX encBool := by
    have h := ComputableInPolyTime.comp v2 hT'; exact h
  have a5 : ComputableInPolyTime (fun x : X => canonAll x.1) encX encBool := by
    have h := ComputableInPolyTime.comp canonAll_polyTime hS; exact h
  have a6 : ComputableInPolyTime (fun x : X => canonAll x.2.1) encX encBool := by
    have h := ComputableInPolyTime.comp canonAll_polyTime hS'; exact h
  have a7 : ComputableInPolyTime (fun x : X => wfB x.1) encX encBool := by
    have h := ComputableInPolyTime.comp wfB_polyTime hS; exact h
  have a8 : ComputableInPolyTime (fun x : X => wfB x.2.1) encX encBool := by
    have h := ComputableInPolyTime.comp wfB_polyTime hS'; exact h
  have a9 : ComputableInPolyTime (fun x : X => headVarsB x.1 x.2.1) encX encBool := by
    have h := ComputableInPolyTime.comp headVarsB_polyTime (hS.prod hS'); exact h
  exact (((((((a1.bool_and' a2).bool_and' a3).bool_and' a4).bool_and' a5).bool_and' a6).bool_and'
    a7).bool_and' a8).bool_and' a9

abbrev encQ : X × W ↪ List Bool := encPair encX encW

theorem theTree_polyTime' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Stack}
    (hf : ComputableInPolyTime f encIn encSt) :
    ComputableInPolyTime (fun x => theTree (f x)) encIn (encList encTTok) := by
  unfold theTree
  have h1 := ComputableInPolyTime.listHeadDWithInput (fallback := fun _ => []) hf
    (ComputableInPolyTime.const _)
  exact ComputableInPolyTime.listHeadDWithInput (fallback := fun _ => []) h1
    (ComputableInPolyTime.const _)

theorem matchB_polyTime : ComputableInPolyTime
    (fun q : X × W => matchB q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2) encQ encBool := by
  unfold matchB
  have hS : ComputableInPolyTime (fun q : X × W => q.1.1) encQ (encList encPTok) := by fun_prop
  have hS' : ComputableInPolyTime (fun q : X × W => q.1.2.1) encQ (encList encPTok) := by fun_prop
  have hT : ComputableInPolyTime (fun q : X × W => q.1.2.2.1) encQ (encList encTTok) := by fun_prop
  have hT' : ComputableInPolyTime (fun q : X × W => q.1.2.2.2) encQ (encList encTTok) := by fun_prop
  have hp : ComputableInPolyTime (fun q : X × W => q.2.1) encQ encUnary := by fun_prop
  have hE : ComputableInPolyTime (fun q : X × W => q.2.2) encQ (encList encE) := by fun_prop
  have hI := inst_polyTime' hE hS
  have hI' := inst_polyTime' hE hS'
  have hJ := theTree_polyTime' hI
  have hJ' := theTree_polyTime' hI'
  have c1 : ComputableInPolyTime (fun q : X × W => decide (inst q.2.2 q.1.1 = [[theTree (inst q.2.2 q.1.1)]])) encQ encBool := by
    refine ComputableInPolyTime.decide_eq' hI ?_
    exact ComputableInPolyTime.cons' (ComputableInPolyTime.cons' hJ (ComputableInPolyTime.const _)) (ComputableInPolyTime.const _)
  have c2 : ComputableInPolyTime (fun q : X × W => decide (inst q.2.2 q.1.2.1 = [[theTree (inst q.2.2 q.1.2.1)]])) encQ encBool := by
    refine ComputableInPolyTime.decide_eq' hI' ?_
    exact ComputableInPolyTime.cons' (ComputableInPolyTime.cons' hJ' (ComputableInPolyTime.const _)) (ComputableInPolyTime.const _)
  have hp0 : ComputableInPolyTime (fun q : X × W => decide (0 < q.2.1)) encQ encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hp
  have r1 : ComputableInPolyTime (fun q : X × W => rootIntB q.1.1) encQ encBool := by
    have h := ComputableInPolyTime.comp rootIntB_polyTime hS
    exact h
  have r2 : ComputableInPolyTime (fun q : X × W => rootIntB q.1.2.1) encQ encBool := by
    have h := ComputableInPolyTime.comp rootIntB_polyTime hS'
    exact h
  have hlen : ComputableInPolyTime (fun q : X × W => q.2.1 + (theTree (inst q.2.2 q.1.1)).length) encQ encUnary := by
    have h := (ComputableInPolyTime.length_list encTTok).comp hJ
    fun_prop
  have hpre : ComputableInPolyTime (fun q : X × W => q.1.2.2.1.take q.2.1) encQ (encList encTTok) :=
    ComputableInPolyTime.listTakeWithInput hT hp
  have hsuf : ComputableInPolyTime (fun q : X × W => q.1.2.2.1.drop (q.2.1 + (theTree (inst q.2.2 q.1.1)).length)) encQ (encList encTTok) :=
    ComputableInPolyTime.listDropWithInput hT hlen
  have e1 := ComputableInPolyTime.decide_eq' hT
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hpre hJ) hsuf)
  have e2 := ComputableInPolyTime.decide_eq' hT'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hpre hJ') hsuf)
  fun_prop

theorem checkF_polyTime : ComputableInPolyTime checkF encQ encBool := by
  unfold checkF
  have h1 : ComputableInPolyTime (fun q : X × W => syntaxB q.1) encQ encBool := by
    have h := ComputableInPolyTime.comp syntaxB_polyTime (ComputableInPolyTime.fst encX encW)
    exact h
  have h2 : ComputableInPolyTime (fun q : X × W => entriesValid q.2.2) encQ encBool := by
    have hE : ComputableInPolyTime (fun q : X × W => q.2.2) encQ (encList encE) := by fun_prop
    have h := ComputableInPolyTime.comp entriesValid_polyTime hE
    exact h
  exact (h1.bool_and' h2).bool_and' matchB_polyTime

end Proof
