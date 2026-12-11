import Proof.Witness
import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Polynomial-time certificates for the verifier of the image test
-/

namespace Proof

open Problem Turing.MultiTapeTM ComputableInPolyTime Spec

/-- The encoding of a fact of an image instance: values in unary. -/
abbrev encFact : Fact ↪ List Bool := encPair encNat (encList encUnary)

/-- Parameters of an assignment given by values `hl` on variables `vs`. -/
abbrev encAsg : List ℕ × List ℕ ↪ List Bool := encPair (encList encNat) (encList encUnary)

theorem polyTime_vars : ComputableInPolyTime vars encCQ (encList encNat) := by
  unfold vars
  refine listAppend' (encCQ_head_polyTime id') ?_
  exact flatMapWith (encAtom_args_polyTime (snd _ _)) (const ()) (encCQ_body_polyTime id')
    (encP := encUnit)

theorem polyTime_look :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => look p.1.1 p.1.2 p.2)
      (encPair encAsg encNat) encUnary := by
  unfold look
  exact listGetDWithInput ((snd _ _).comp (fst _ _))
    (idxOfWithInput ((fst _ _).comp (fst _ _)) (snd _ _)) 0

/-- Mapping a represented assignment over a computed list. -/
theorem polyTime_mapLook {γ : Type} {encIn : γ ↪ List Bool} {par : γ → List ℕ × List ℕ}
    {list : γ → List ℕ} (hpar : ComputableInPolyTime par encIn encAsg)
    (hlist : ComputableInPolyTime list encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (list x).map (look (par x).1 (par x).2)) encIn
      (encList encUnary) :=
  mapWith polyTime_look hpar hlist

theorem polyTime_factAtom :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × Atom => (p.2.rel, p.2.args.map (look p.1.1 p.1.2)))
      (encPair encAsg encAtom) encFact :=
  (encAtom_rel_polyTime (snd _ _)).prod
    (polyTime_mapLook (fst _ _) (encAtom_args_polyTime (snd _ _)))

theorem polyTime_factsOf {γ : Type} {encIn : γ ↪ List Bool} {par : γ → List ℕ × List ℕ}
    {q : γ → CQ} (hpar : ComputableInPolyTime par encIn encAsg)
    (hq : ComputableInPolyTime q encIn encCQ) :
    ComputableInPolyTime (fun x => factsOf (q x) (look (par x).1 (par x).2)) encIn
      (encList encFact) := by
  unfold factsOf
  exact mapWith polyTime_factAtom hpar (encCQ_body_polyTime hq)

theorem polyTime_cardF {γ : Type} {encIn : γ ↪ List Bool} {par : γ → List ℕ × List ℕ}
    {q : γ → CQ} (hpar : ComputableInPolyTime par encIn encAsg)
    (hq : ComputableInPolyTime q encIn encCQ) :
    ComputableInPolyTime (fun x => cardF (q x) (look (par x).1 (par x).2)) encIn encUnary := by
  unfold cardF
  exact (length_list encFact).comp
    (eraseDupsByWithInput (polyTime_factsOf hpar hq) (decide_eq' (fst _ _).snd' (snd _ _)))

/-- The assignment `gOf` of the witness, as a function of its parameters. -/
theorem polyTime_gval :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
        gOf p.1.1.1 p.1.2.1 (look p.1.1.1 p.1.1.2) p.1.2.2 p.2)
      (encPair (encPair encAsg encAsg) encNat) encUnary := by
  unfold gOf
  have hvs : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ => p.1.1.1)
      (encPair (encPair encAsg encAsg) encNat) (encList encNat) := (fst _ _).fst'.fst'
  have hvs' : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ => p.1.2.1)
      (encPair (encPair encAsg encAsg) encNat) (encList encNat) := (fst _ _).snd'.fst'
  have hjl : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ => p.1.2.2)
      (encPair (encPair encAsg encAsg) encNat) (encList encUnary) := (fst _ _).snd'.snd'
  have hidx := listGetDWithInput hvs
    (listGetDWithInput hjl (idxOfWithInput hvs' (snd _ _)) 0) 0
  exact polyTime_look.comp ((fst _ _).fst'.prod hidx)

theorem polyTime_chk {γ : Type} {encIn : γ ↪ List Bool} {q q' : γ → CQ} {hl jl : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encCQ) (hq' : ComputableInPolyTime q' encIn encCQ)
    (hhl : ComputableInPolyTime hl encIn (encList encUnary))
    (hjl : ComputableInPolyTime jl encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => chk (q x) (q' x) (look (vars (q x)) (hl x)) (jl x)) encIn
      encBool := by
  unfold chk
  have hpar : ComputableInPolyTime (fun x => (vars (q x), hl x)) encIn encAsg :=
    (polyTime_vars.comp hq).prod hhl
  have hpar2 : ComputableInPolyTime (fun x => ((vars (q x), hl x), (vars (q' x), jl x))) encIn
      (encPair encAsg encAsg) := hpar.prod ((polyTime_vars.comp hq').prod hjl)
  have hmapG {δ : Type} {encD : δ ↪ List Bool} {par : δ → (List ℕ × List ℕ) × (List ℕ × List ℕ)}
      {list : δ → List ℕ} (hp : ComputableInPolyTime par encD (encPair encAsg encAsg))
      (hlist : ComputableInPolyTime list encD (encList encNat)) :
      ComputableInPolyTime (fun x => (list x).map
        (gOf (par x).1.1 (par x).2.1 (look (par x).1.1 (par x).1.2) (par x).2.2)) encD
        (encList encUnary) :=
    mapWith polyTime_gval hp hlist
  refine bool_and' (allWithInput (encCQ_body_polyTime hq') ?_) ?_
  · refine decide_mem (polyTime_factsOf (par := fun p : γ × Atom => (vars (q p.1), hl p.1))
      (q := fun p : γ × Atom => q p.1) (hpar.comp (fst _ _)) (hq.comp (fst _ _))) ?_
    exact (encAtom_rel_polyTime (snd _ _)).prod
      (hmapG (hpar2.comp (fst _ _)) (encAtom_args_polyTime (snd _ _)))
  · exact decide_eq' (hmapG hpar2 (encCQ_head_polyTime hq'))
      (polyTime_mapLook hpar (encCQ_head_polyTime hq))

end Proof
