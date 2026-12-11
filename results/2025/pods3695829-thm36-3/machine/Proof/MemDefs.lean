import Proof.HardDefs

open Turing.MultiTapeTM ComputableInPolyTime Problem

namespace ProofAux

/-! ## The certificate: the spine of a linear proof tree

A step is `(hs, (hd, body))`: the values `hs` of the variables of the program (in the order of
`vars`), the head fact `hd` and the body facts `body` of a rule application. -/

abbrev Step := List ℕ × (Fact × List Fact)
abbrev InL := List Fact × (List ℕ × List (Fact × ℕ))
abbrev X := InL × List Step

def encStep : Step ↪ List Bool := encPair (encList encNat) (encPair Spec.encFact (encList Spec.encFact))
def encInL : InL ↪ List Bool :=
  encPair (encList Spec.encFact) (encPair (encList encNat) (encList (encPair Spec.encFact encNat)))
def encX : X ↪ List Bool := encPair encInL (encList encStep)

variable (Q : Param)

def vars : List ℕ := Q.program.flatMap fun σ => (σ.head :: σ.body).flatMap (·.args)

def hOf (hs : List ℕ) (x : ℕ) : ℕ := hs.getD ((vars Q).idxOf x) 0

def isInt (f : Fact) : Bool := isIntensionalB Q.program f.pred

def stepOK (σ : Rule) (s : Step) : Bool :=
  decide (σ.head.inst (hOf Q s.1) = s.2.1) && decide (σ.body.map (Atom.inst (hOf Q s.1)) = s.2.2)

def stepValid (s : Step) : Bool := Q.program.any fun σ => stepOK Q σ s

def leavesW (w : List Step) : List Fact := w.flatMap fun s => s.2.2.filter fun f => !isInt Q f

def labelsW (w : List Step) : List Fact := w.flatMap fun s => s.2.1 :: s.2.2

def chainOK (w : List Step) : Bool :=
  decide (w.map (fun s => s.2.2.filter (isInt Q)) = w.tail.map (fun s => [s.2.1]) ++ [[]])

def schPreds : List ℕ := Q.program.flatMap fun σ => (σ.head :: σ.body).map (·.pred)

def extPreds : List ℕ := (schPreds Q).filter fun p => !isIntensionalB Q.program p

def inDomB (dbL : List Fact) (c : ℕ) : Bool := dbL.any fun f => decide (c ∈ f.args)

def extTest (f : Fact) : Bool :=
  (extPreds Q).any fun p => decide (f.pred = p) && decide (f.args.length = Q.ar p)

/-- The syntactic well-formedness of the input. -/
def wfB (x : InL) : Bool :=
  x.1.all (extTest Q) &&
  decide (x.2.1.length = Q.ar Q.answer) &&
  x.2.1.all (inDomB x.1) &&
  x.2.2.all (fun p => decide (p.1 ∈ x.1) && decide (0 < p.2)) &&
  x.2.2.all (fun p => x.2.2.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2))

/-- The check of a spine. -/
def validB (x : InL) (w : List Step) : Bool :=
  !w.isEmpty &&
  decide ((w.map (·.2.1)).headD ⟨0, []⟩ = ⟨Q.answer, x.2.1⟩) &&
  w.all (stepValid Q) &&
  chainOK Q w &&
  (labelsW w).all (fun f => f.args.all (inDomB x.1)) &&
  (leavesW Q w).all (fun f => decide (f ∈ x.1)) &&
  decide (w.map (·.2.1)).Nodup &&
  x.2.2.all (fun p => decide ((leavesW Q w).count p.1 = p.2)) &&
  (leavesW Q w).all (fun f => x.2.2.any fun p => decide (p.1 = f))

def checkX (x : X) : Bool := wfB Q x.1 && validB Q x.1 x.2

/-! ## Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem isInt_polyTime {f : γ → Fact} (hf : ComputableInPolyTime f enc Spec.encFact) :
    ComputableInPolyTime (fun x => isInt Q (f x)) enc encBool := by
  unfold isInt isIntensionalB
  apply anyConst
  intro σ _
  exact beq (const _) (fact_pred.comp hf)

theorem inDomB_polyTime {dbL : γ → List Fact} {c : γ → ℕ}
    (hdb : ComputableInPolyTime dbL enc (encList Spec.encFact))
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x => inDomB (dbL x) (c x)) enc encBool := by
  unfold inDomB
  apply anyWithInput hdb
  exact decide_mem (fact_args.comp (snd _ _)) (hc.comp (fst _ _))

theorem inst_polyTime {hs : γ → List ℕ} (hhs : ComputableInPolyTime hs enc (encList encNat))
    (a : Atom) : ComputableInPolyTime (fun x => a.inst (hOf Q (hs x))) enc Spec.encFact := by
  unfold Atom.inst hOf
  apply fact_mk (const _)
  apply mapConst
  intro v _
  exact listGetDWithInput hhs (const _) 0

theorem stepOK_polyTime (σ : Rule) {s : γ → Step} (hs : ComputableInPolyTime s enc encStep) :
    ComputableInPolyTime (fun x => stepOK Q σ (s x)) enc encBool := by
  have h1 : ComputableInPolyTime (fun x => (s x).1) enc (encList encNat) := (fst _ _).comp hs
  have h2 : ComputableInPolyTime (fun x => (s x).2.1) enc Spec.encFact :=
    (fst _ _).comp ((snd _ _).comp hs)
  have h3 : ComputableInPolyTime (fun x => (s x).2.2) enc (encList Spec.encFact) :=
    (snd _ _).comp ((snd _ _).comp hs)
  unfold stepOK
  apply bool_and' (decide_eq' (inst_polyTime Q h1 _) h2)
  apply decide_eq' _ h3
  exact mapConst _ fun a _ => inst_polyTime Q h1 a

theorem wfB_polyTime : ComputableInPolyTime (wfB Q) encInL encBool := by
  unfold wfB encInL
  have hdb := fst (encList Spec.encFact) (encPair (encList encNat) (encList (encPair Spec.encFact encNat)))
  have ht := (snd (encList Spec.encFact) (encPair (encList encNat) (encList (encPair Spec.encFact encNat)))).fst'
  have hb := (snd (encList Spec.encFact) (encPair (encList encNat) (encList (encPair Spec.encFact encNat)))).snd'
  refine bool_and' (bool_and' (bool_and' (bool_and' ?_ ?_) ?_) ?_) ?_
  · apply allWithInput hdb
    unfold extTest
    apply anyConst
    intro p _
    exact bool_and' (decide_eq' (fact_pred.comp (snd _ _)) (const p))
      (decide_eq' ((length_list encNat).comp (fact_args.comp (snd _ _))) (const (Q.ar p)))
  · exact decide_eq' ((length_list encNat).comp ht) (const _)
  · apply allWithInput ht
    exact inDomB_polyTime (hdb.comp (fst _ _)) (snd _ _)
  · apply allWithInput hb
    exact bool_and' (decide_mem (hdb.comp (fst _ _)) (snd _ _).fst')
      (binary_lt' (const 0) (snd _ _).snd')
  · apply allWithInput hb
    apply allWithInput (hb.comp (fst _ _))
    exact bool_or' (bool_not.comp (decide_eq' (fst _ _).snd'.fst' (snd _ _).fst'))
      (decide_eq' (fst _ _).snd'.snd' (snd _ _).snd')

theorem leavesW_polyTime {w : γ → List Step} (hw : ComputableInPolyTime w enc (encList encStep)) :
    ComputableInPolyTime (fun x => leavesW Q (w x)) enc (encList Spec.encFact) := by
  unfold leavesW
  apply flatMapWithInput hw
  unfold encStep
  exact filterWithInput (snd _ _).snd'.snd' (bool_not.comp (isInt_polyTime Q (snd _ _)))

theorem validB_polyTime : ComputableInPolyTime (fun x : X => validB Q x.1 x.2) encX encBool := by
  unfold validB encX
  have hw := snd encInL (encList encStep)
  have hx1 := fst encInL (encList encStep)
  unfold encInL at hx1
  have hdb := hx1.fst'
  have ht := hx1.snd'.fst'
  have hb := hx1.snd'.snd'
  have hleaves := leavesW_polyTime Q hw
  unfold encStep at hw
  refine bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact bool_not.comp ((listIsEmpty' _).comp hw)
  · exact decide_eq' (listHeadDWithInput (mapWithInput hw (snd _ _).snd'.fst') (const _))
      (fact_mk (const _) ht)
  · apply allWithInput hw
    unfold stepValid
    apply anyConst
    intro σ _
    exact stepOK_polyTime Q σ (snd _ _)
  · unfold chainOK
    apply decide_eq'
    · exact mapWithInput hw (filterWithInput (snd _ _).snd'.snd' (isInt_polyTime Q (snd _ _)))
    · exact listAppend' (mapWithInput ((listTail _).comp hw) (cons' (snd _ _).snd'.fst' (const [])))
        (const [[]])
  · unfold labelsW
    apply allWithInput (flatMapWithInput hw (cons' (snd _ _).snd'.fst' (snd _ _).snd'.snd'))
    exact allWithInput (fact_args.comp (snd _ _)) (inDomB_polyTime (hdb.comp (fst _ _).fst') (snd _ _))
  · exact allWithInput hleaves (decide_mem (hdb.comp (fst _ _)) (snd _ _))
  · exact decide_nodup (mapWithInput hw (snd _ _).snd'.fst')
  · apply allWithInput hb
    exact decide_eq' (unary_to_binary.comp (countWithInput (hleaves.comp (fst _ _)) (snd _ _).fst'))
      (snd _ _).snd'
  · apply allWithInput hleaves
    exact anyWithInput (hb.comp (fst _ _)) (decide_eq' (snd _ _).fst' (fst _ _).snd')

theorem checkX_polyTime : ComputableInPolyTime (checkX Q) encX encBool := by
  unfold checkX
  exact bool_and' ((wfB_polyTime Q).comp (fst _ _)) (validB_polyTime Q)

end PolyTime

end ProofAux
