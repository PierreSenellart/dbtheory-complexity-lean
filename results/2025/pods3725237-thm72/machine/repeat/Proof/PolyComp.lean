import Proof.Comp

set_option linter.unusedSectionVars false

namespace PartB

open Turing Turing.MultiTapeTM Chains Ltr PolyC
open scoped Spec PolyC

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

variable (M : MultiTapeTM k Bool Q) (d c : ℕ)

@[fun_prop]
theorem inIdx_polyTime {γ : Type} {encIn : γ ↪ List Bool} {x : γ → List Bool} {ip : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encBits) (hip : ComputableInPolyTime ip encIn encUnary) :
    ComputableInPolyTime (fun g => inIdx (x g) (ip g)) encIn encUnary := by
  unfold inIdx
  polytime

@[fun_prop]
theorem hcode_polyTime {γ : Type} {encIn : γ ↪ List Bool} {ip : γ → ℕ} {hc : γ → ℕ}
    (hip : ComputableInPolyTime ip encIn encUnary) (hhc : ComputableInPolyTime hc encIn encNat) :
    ComputableInPolyTime (fun g => hcode k Q (ip g) (hc g)) encIn encNat := by
  unfold hcode
  polytime

@[fun_prop]
theorem hdrsC_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} (cores : List ℕ)
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun g => hdrsC k Q (n g) cores) encIn (encList encNat) := by
  unfold hdrsC
  refine .flatMapWithInput (by polytime) ?_
  exact ComputableInPolyTime.mapConst cores (fun hc _ => by polytime)

@[fun_prop]
theorem fixedC_polyTime {γ : Type} {encIn : γ ↪ List Bool} {cs : γ → List (List ℕ)}
    (h : ComputableInPolyTime cs encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun g => fixedC (cs g)) encIn
      (encList (encPair (encList encNat) (encList encNat))) := by
  unfold fixedC
  polytime

theorem gStepsC_polyTime (β : Bool) (L : Option (Content k)) (cv : Content k)
    (R : Option (Content k)) (core : HdrCore k Q) :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ =>
      gStepsC M p.1.1 (p.1.1.length ^ d + c) p.1.2 β L cv R core p.2)
      (encPair (encPair encBits encUnary) encUnary) encChain := by
  cases L <;> cases R <;>
  · simp only [gStepsC, leftC, rightC, bitsC, sel3, cDelim, cHdr, cBit, cBits, cStart]
    refine encChain_mk_polyTime (by polytime) ?_
    refine .listAppend' ?_ (by polytime)
    refine .listAppend' ?_ (by polytime)
    refine .listAppend' ?_ (by polytime)
    refine .listAppend' ?_ (by polytime)
    refine .listAppend' ?_ (by polytime)
    polytime

theorem gChainsC_polyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => gChainsC M p.1 (p.1.length ^ d + c) p.2)
      (encPair encBits encUnary) (encList encChain) := by
  unfold gChainsC
  refine ComputableInPolyTime.flatMapConst _ (fun β _ => ?_)
  refine ComputableInPolyTime.flatMapConst _ (fun L _ => ?_)
  refine ComputableInPolyTime.flatMapConst _ (fun cv _ => ?_)
  refine ComputableInPolyTime.flatMapConst _ (fun R _ => ?_)
  refine .flatMapWithInput (by polytime) ?_
  exact ComputableInPolyTime.mapConst _ (fun core _ => gStepsC_polyTime M d c β L cv R core)

@[fun_prop]
theorem badHdrC_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n ip₁ so₁ : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (h1 : ComputableInPolyTime ip₁ encIn encUnary)
    (h2 : ComputableInPolyTime so₁ encIn encUnary) :
    ComputableInPolyTime (fun g => badHdrC k Q (n g) (ip₁ g) (so₁ g)) encIn (encList encNat) := by
  unfold badHdrC
  refine .flatMapWithInput (by polytime) ?_
  refine ComputableInPolyTime.mapFilterConst _ (fun core _ => ?_) (fun core _ => ?_)
  · polytime
  · polytime

@[fun_prop]
theorem mvNat_polyTime (dd : SignType) {γ : Type} {encIn : γ ↪ List Bool} {n ip : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hip : ComputableInPolyTime ip encIn encUnary) :
    ComputableInPolyTime (fun g => mvNat (n g) (ip g) dd) encIn encUnary := by
  rcases dd with _ | _ | _ <;> simp only [mvNat, reduceCtorEq, if_false, if_true] <;> polytime

theorem fHdrC_polyTime (core : HdrCore k Q) :
    ComputableInPolyTime (fun p : List Bool × ℕ => fHdrC M p.1 core p.2)
      (encPair encBits encUnary) encChain := by
  unfold fHdrC sel3
  refine encChain_mk_polyTime (by polytime) ?_
  refine .cons' ?_ ?_
  · polytime
  · refine .cons' ?_ (by polytime)
    polytime

theorem fixedC_append (a b : List (List ℕ)) : fixedC (a ++ b) = fixedC a ++ fixedC b :=
  List.map_append

theorem fixedC_replicate (m : ℕ) (v : List ℕ) :
    fixedC (List.replicate m v) = List.replicate m (v, ([] : List ℕ)) := by
  simp [fixedC, List.map_replicate]

theorem fixedC_cons (v : List ℕ) (l : List (List ℕ)) :
    fixedC (v :: l) = (v, ([] : List ℕ)) :: fixedC l := rfl

theorem fixedC_nil : fixedC [] = [] := rfl

macro "chain_poly" : tactic => `(tactic| (
  simp only [fixedC_append, fixedC_replicate, fixedC_cons, fixedC_nil, List.cons_append,
    List.nil_append, List.append_assoc]
  refine encChain_mk_polyTime (by polytime) ?_
  repeat' (first | (refine .cons' ?_ ?_) | (refine .listAppend' ?_ ?_) | polytime)))

theorem fIncCC_polyTime (β : Bool) :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ =>
      fIncCC (k := k) (p.1.1.length ^ d + c) p.1.2 p.2 β)
      (encPair (encPair encBits encUnary) encUnary) encChain := by
  unfold fIncCC cBit cBits; chain_poly

theorem fChainsC_polyTime :
    ComputableInPolyTime (fun x : List Bool => fChainsC M x (x.length ^ d + c))
      encBits (encList encChain) := by
  unfold fChainsC
  refine .listAppend' ?_ ?_
  rotate_right
  · refine .flatMapWithInput (by polytime) ?_
    exact ComputableInPolyTime.mapConst _ (fun core _ => fHdrC_polyTime M core)
  refine .listAppend' ?_ ?_
  rotate_right
  · refine ComputableInPolyTime.flatMapConst _ (fun i _ => ?_)
    unfold fReadC cInner cBits
    polytime
  refine .listAppend' ?_ ?_
  rotate_right
  · refine .flatMapWithInput (by polytime) ?_
    refine .flatMapWithInput (by polytime) ?_
    have h1 := fIncCC_polyTime (k := k) d c false
    have h2 := fIncCC_polyTime (k := k) d c true
    polytime
  refine .listAppend' ?_ ?_
  rotate_right
  · refine .flatMapWithInput (by polytime) ?_
    refine .mapWithInput (by polytime) ?_
    unfold fIncAC cBit cBits
    chain_poly
  refine .listAppend' ?_ ?_
  rotate_right
  · refine .mapWithInput (by polytime) ?_
    unfold fIncBC cBit cBits
    chain_poly
  refine .listAppend' ?_ ?_
  rotate_right
  · refine .mapWithInput (by polytime) ?_
    unfold fC2C cBit cBits cHdr
    chain_poly
  refine .listAppend' ?_ ?_
  rotate_right
  · unfold fC1C fixedC cBit cBits cDelim cHdr cStart
    polytime
  refine .listAppend' ?_ ?_
  rotate_right
  · refine .mapWithInput (by polytime) ?_
    unfold fS2C cBits cHdr cStart
    chain_poly
  · refine .cons' ?_ (.cons' ?_ (.cons' ?_ (by polytime)))
    · unfold fS1C cBits cDelim cHdr cStart; chain_poly
    · unfold fS3C cBits cStart; chain_poly
    · unfold fOvC cBit; chain_poly

theorem unionC_polyTime {γ : Type} {encIn : γ ↪ List Bool} {W : γ → ℕ} {chs : γ → List Chain}
    (hW : ComputableInPolyTime W encIn encUnary)
    (hc : ComputableInPolyTime chs encIn (encList encChain)) :
    ComputableInPolyTime (fun g => unionC (W g) (chs g)) encIn Spec.encNFA := by
  have h := unionC_polyTime'.comp (hW.prod hc)
  exact h

theorem kChainC_polyTime :
    ComputableInPolyTime (fun x : List Bool => kChainC M x (x.length ^ d + c)) encBits encChain := by
  unfold kChainC cBit cBits cStart cHdr
  generalize (3 + cIdx (blank0 : Content k)) = a0
  generalize (3 + cIdx (blank1 : Content k)) = a1
  generalize hcode k Q 1 (hcIdx (h0 M).core) = a2
  generalize coresC k Q (fun c => c.1 = none ∧ c.2.1 = .one true) = accC
  generalize coresC k Q (fun _ => True) = allC
  generalize cCont k = cc
  chain_poly

theorem autLsC_polyTime :
    ComputableInPolyTime (fun x : List Bool => (List.range (x.length ^ d + c)).map fun j =>
      unionC (stride (x.length ^ d + c)) (gChainsC M x (x.length ^ d + c) j ++
        fChainsC M x (x.length ^ d + c))) encBits (encList Spec.encNFA) := by
  refine .mapWithInput (by polytime) ?_
  refine unionC_polyTime (by unfold stride; polytime) (.listAppend' (gChainsC_polyTime M d c) ?_)
  exact (fChainsC_polyTime M d c).comp (ComputableInPolyTime.fst encBits encUnary)

theorem reduceC_polyTime :
    ComputableInPolyTime (fun x : List Bool => reduceC M x (x.length ^ d + c)) encBits Spec.enc := by
  have hK := unionC_polyTime (W := fun x : List Bool => stride (x.length ^ d + c))
    (chs := fun x => [kChainC M x (x.length ^ d + c)]) (by unfold stride; polytime)
    (.cons' (kChainC_polyTime M d c) (by polytime))
  have hL := autLsC_polyTime M d c
  unfold reduceC PartA.inst PartA.query PartA.deltaAtoms Problem.NFAData.letter Spec.enc alpha n₀
  generalize CC k = cck
  generalize HC k Q = hck
  refine Spec.encInstance_mk_polyTime (by polytime) ?_ (by polytime)
  refine Spec.encUCRPQ_mk_polyTime (by polytime) ?_
  refine .cons' ?_ (by polytime)
  refine Spec.encCRPQ_mk_polyTime (by polytime) ?_
  refine .listAppend' ?_ ?_
  · refine .cons' (Spec.encAtom_mk_polyTime (by polytime) hK (by polytime)) ?_
    refine .cons' (Spec.encAtom_mk_polyTime (by polytime) ?_ (by polytime)) ?_
    · refine Spec.encNFA_mk_polyTime ?_ (by polytime) (by polytime)
      unfold Spec.encTransition; polytime
    refine .cons' (Spec.encAtom_mk_polyTime (by polytime) ?_ (by polytime)) (by polytime)
    refine Spec.encNFA_mk_polyTime ?_ (by polytime) (by polytime)
    unfold Spec.encTransition; polytime
  · refine .mapWithInput hL ?_
    exact Spec.encAtom_mk_polyTime (by polytime) (by polytime) (by polytime)

end PartB
