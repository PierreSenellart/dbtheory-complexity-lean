import Proof.SortBits
import Proof.Construction
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-! # The reduction `inst` is computable in polynomial time into `Spec.enc` -/

namespace Proof

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Logic.PL Cslib.Complexity

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem bitsCode_pt {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => Spec.bitsCode (w x)) encIn encBits := by
  unfold Spec.bitsCode
  refine bitsAppend ?_ (const _)
  exact flatMapToBitsWithInput (bitsToList.comp hw)
    ((of_finite (fun b : Bool => [true, b]) (encIn := encBool) (encOut := encBits)).comp
      (snd _ _))

theorem natCode_pt {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => Spec.natCode (n x)) encIn encBits := by
  unfold Spec.natCode
  exact bitsCode_pt (by fun_prop)

theorem listCode_pt {β : Type} {encB : β ↪ List Bool} {e : β → List Bool}
    (he : ComputableInPolyTime e encB encBits)
    {l : γ → List β} (hl : ComputableInPolyTime l encIn (encList encB)) :
    ComputableInPolyTime (fun x => Spec.listCode e (l x)) encIn encBits := by
  unfold Spec.listCode
  refine bitsAppend ?_ (const _)
  exact flatMapToBitsWithInput hl (bitsAppend (const [true]) (he.comp (snd _ _)))

theorem factCode_pt {rel : γ → ℕ} {args : γ → List ℕ}
    (hrel : ComputableInPolyTime rel encIn encNat)
    (hargs : ComputableInPolyTime args encIn (encList encNat)) :
    ComputableInPolyTime (fun x => Spec.factCode ⟨rel x, args x⟩) encIn encBits := by
  unfold Spec.factCode
  exact bitsAppend (natCode_pt hrel) (listCode_pt (natCode_pt id') hargs)

theorem natList_cons_pt {a : γ → ℕ} {l : γ → List ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => a x :: l x) encIn (encList encNat) :=
  (ComputableInPolyTime.cons encNat).comp (ha.prod hl)

theorem natList_nil_pt : ComputableInPolyTime (fun _ : γ => ([] : List ℕ)) encIn (encList encNat) :=
  const []

/-- Code of `L(v, p)`. -/
theorem lfactCode_pt {v p : γ → ℕ} (hv : ComputableInPolyTime v encIn encNat)
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => Spec.factCode (lfact (v x) (p x))) encIn encBits :=
  factCode_pt (const 1) (natList_cons_pt hv (natList_cons_pt hp natList_nil_pt))

theorem litArgs_pt {l : γ → Literal ℕ} (hl : ComputableInPolyTime l encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => litArgs (l x)) encIn (encList encNat) := by
  unfold litArgs
  refine natList_cons_pt ((fst _ _).comp hl) (natList_cons_pt ?_ natList_nil_pt)
  exact (of_finite (fun b : Bool => (!b).toNat) (encIn := encBool) (encOut := encNat)).comp
    ((snd _ _).comp hl)

theorem lit1_pt {c : γ → Clause ℕ} (hc : ComputableInPolyTime c encIn (encClause encNat)) :
    ComputableInPolyTime (fun x => lit1 (c x)) encIn (encPair encNat encBool) := by
  unfold lit1
  exact listHeadDWithInput hc (const _)

theorem lit2_pt {c : γ → Clause ℕ} (hc : ComputableInPolyTime c encIn (encClause encNat)) :
    ComputableInPolyTime (fun x => lit2 (c x)) encIn (encPair encNat encBool) := by
  unfold lit2
  exact listHeadDWithInput (listDropWithInput hc (const 1)) (lit1_pt hc)

theorem lit3_pt {c : γ → Clause ℕ} (hc : ComputableInPolyTime c encIn (encClause encNat)) :
    ComputableInPolyTime (fun x => lit3 (c x)) encIn (encPair encNat encBool) := by
  unfold lit3
  exact listHeadDWithInput (listDropWithInput hc (const 2)) (lit2_pt hc)

theorem clauseFactCode_pt {c : γ → Clause ℕ}
    (hc : ComputableInPolyTime c encIn (encClause encNat)) :
    ComputableInPolyTime (fun x => Spec.factCode (clauseFact (c x))) encIn encBits := by
  unfold clauseFact
  refine factCode_pt (const 0) ?_
  exact (listAppend encNat).comp (((listAppend encNat).comp
    ((litArgs_pt (lit1_pt hc)).prod (litArgs_pt (lit2_pt hc)))).prod (litArgs_pt (lit3_pt hc)))

/-- The codes of the endogenous facts. -/
def endoCodes (x : CNF ℕ × ℕ) : List (List Bool) :=
  (x.1.vars.flatMap fun v => [Spec.factCode (lfact v 0), Spec.factCode (lfact v 1)]) ++
    (List.range x.2).map (fun k => Spec.factCode (lfact k 2)) ++ [Spec.factCode mu]

/-- The codes of the exogenous facts. -/
def exoCodes (x : CNF ℕ × ℕ) : List (List Bool) :=
  (nonemptyClauses x.1).map (fun c => Spec.factCode (clauseFact c)) ++
    x.1.vars.map (fun v => Spec.factCode (pairFact v)) ++
    (List.range x.2).map (fun k => Spec.factCode (dummyClause k))

theorem map_endoList (x : CNF ℕ × ℕ) : (endoList x.1 x.2).map Spec.factCode = endoCodes x := by
  simp [endoList, endoCodes, varFacts, dummyFacts, List.map_flatMap]

theorem map_exoList (x : CNF ℕ × ℕ) : (exoList x.1 x.2).map Spec.factCode = exoCodes x := by
  simp [exoList, exoCodes, Function.comp_def]

abbrev encIn2 : CNF ℕ × ℕ ↪ List Bool := encPair encCNF encUnary

theorem endoCodes_pt : ComputableInPolyTime endoCodes encIn2 (encList encBits) := by
  unfold endoCodes
  have hvars : ComputableInPolyTime (fun x : CNF ℕ × ℕ => x.1.vars) encIn2 (encList encNat) :=
    SAT.computableInPolyTime_vars.comp (fst _ _)
  have hrange : ComputableInPolyTime (fun x : CNF ℕ × ℕ => List.range x.2) encIn2
      (encList encUnary) := range.comp (snd _ _)
  have h1 : ComputableInPolyTime
      (fun x : CNF ℕ × ℕ => x.1.vars.flatMap fun v =>
        [Spec.factCode (lfact v 0), Spec.factCode (lfact v 1)]) encIn2 (encList encBits) := by
    refine flatMapWithInput hvars ?_
    have hv := snd encIn2 encNat
    exact (ComputableInPolyTime.cons encBits).comp ((lfactCode_pt hv (const 0)).prod
      ((ComputableInPolyTime.cons encBits).comp ((lfactCode_pt hv (const 1)).prod (const []))))
  have h2 : ComputableInPolyTime
      (fun x : CNF ℕ × ℕ => (List.range x.2).map (fun k => Spec.factCode (lfact k 2))) encIn2
      (encList encBits) := by
    refine mapWithInput hrange ?_
    exact lfactCode_pt (unary_to_binary.comp (snd _ _)) (const 2)
  exact (listAppend encBits).comp (((listAppend encBits).comp (h1.prod h2)).prod (const _))

theorem exoCodes_pt : ComputableInPolyTime exoCodes encIn2 (encList encBits) := by
  unfold exoCodes
  have hvars : ComputableInPolyTime (fun x : CNF ℕ × ℕ => x.1.vars) encIn2 (encList encNat) :=
    SAT.computableInPolyTime_vars.comp (fst _ _)
  have hrange : ComputableInPolyTime (fun x : CNF ℕ × ℕ => List.range x.2) encIn2
      (encList encUnary) := range.comp (snd _ _)
  have hcl : ComputableInPolyTime (fun x : CNF ℕ × ℕ => nonemptyClauses x.1) encIn2 encCNF := by
    unfold nonemptyClauses
    refine filterWithInput (fst _ _) ?_
    exact (of_finite (fun b : Bool => !b) (encIn := encBool) (encOut := encBool)).comp
      ((listIsEmpty' (encPair encNat encBool)).comp (snd _ _))
  have h1 : ComputableInPolyTime
      (fun x : CNF ℕ × ℕ => (nonemptyClauses x.1).map (fun c => Spec.factCode (clauseFact c)))
      encIn2 (encList encBits) :=
    mapWithInput hcl (clauseFactCode_pt (snd _ _))
  have h2 : ComputableInPolyTime
      (fun x : CNF ℕ × ℕ => x.1.vars.map (fun v => Spec.factCode (pairFact v)))
      encIn2 (encList encBits) := by
    refine mapWithInput hvars ?_
    unfold pairFact
    have hv := snd encIn2 encNat
    exact factCode_pt (const 0) (natList_cons_pt hv (natList_cons_pt (const 1)
      (natList_cons_pt hv (natList_cons_pt (const 0) (natList_cons_pt hv
        (natList_cons_pt (const 0) natList_nil_pt))))))
  have h3 : ComputableInPolyTime
      (fun x : CNF ℕ × ℕ => (List.range x.2).map (fun k => Spec.factCode (dummyClause k)))
      encIn2 (encList encBits) := by
    refine mapWithInput hrange ?_
    unfold dummyClause
    have hv := unary_to_binary.comp (snd encIn2 encUnary)
    exact factCode_pt (const 0) (natList_cons_pt hv (natList_cons_pt (const 2)
      (natList_cons_pt hv (natList_cons_pt (const 2) (natList_cons_pt hv
        (natList_cons_pt (const 2) natList_nil_pt))))))
  exact (listAppend encBits).comp (((listAppend encBits).comp (h1.prod h2)).prod h3)

theorem encode_inst (x : CNF ℕ × ℕ) :
    Spec.encode (inst x) = Spec.listCode Spec.bitsCode (sortBits (endoCodes x)) ++
      Spec.listCode Spec.bitsCode (sortBits (exoCodes x)) ++ Spec.factCode mu := by
  simp only [Spec.encode, inst, setCode_toFinset, map_endoList, map_exoList]

theorem inst_pt : ComputableInPolyTime inst encIn2 Spec.enc := by
  have h : ComputableInPolyTime (fun x => Spec.enc (inst x)) encIn2 encBits := by
    change ComputableInPolyTime (fun x => Spec.encode (inst x)) encIn2 encBits
    simp only [encode_inst]
    have hb := bitsCode_pt (γ := List Bool) (encIn := encBits) id'
    exact bitsAppend (bitsAppend (listCode_pt hb (computableInPolyTime_sortBits.comp endoCodes_pt))
      (listCode_pt hb (computableInPolyTime_sortBits.comp exoCodes_pt))) (const _)
  exact h

end Proof
