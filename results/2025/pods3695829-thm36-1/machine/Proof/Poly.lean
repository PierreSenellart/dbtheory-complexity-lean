import Proof.Defs
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-! # The certificate check runs in polynomial time -/

open Turing.MultiTapeTM Cslib.Complexity
open Problem

namespace Proof.Mem

def encEntry : Entry ↪ List Bool := encPair encNat (encPair (encList encNat) encNat)

def encCert : List Entry ↪ List Bool := encList encEntry

attribute [local fun_prop] Spec.encInstance_mk_polyTime Spec.encFact_mk_polyTime
  Spec.encPred_mk_polyTime Spec.encInstance_db_polyTime Spec.encInstance_tuple_polyTime
  Spec.encFact_pred_polyTime Spec.encFact_args_polyTime Spec.encPred_name_polyTime
  Spec.encPred_arity_polyTime Spec.encInstance_bag_polyTime

@[local fun_prop] theorem bag_poly' {γ : Type} {encIn : γ ↪ List Bool} {g : γ → Instance}
    (hg : ComputableInPolyTime g encIn Spec.encInstance) :
    ComputableInPolyTime (fun x => (g x).bag) encIn (encList (encPair Spec.encFact encNat)) :=
  Spec.encInstance_bag_polyTime hg

@[local fun_prop] theorem edbB_poly (P : Program) :
    ComputableInPolyTime (edbB P) Spec.encPred encBool := by
  unfold edbB
  fun_prop

@[local fun_prop] theorem inDomB_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Fact}
    {g : γ → ℕ} (hf : ComputableInPolyTime f encIn (encList Spec.encFact))
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => inDomB (f x) (g x)) encIn encBool := by
  unfold inDomB
  fun_prop

@[local fun_prop] theorem bagMu_poly {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List (Fact × ℕ)} {g : γ → Fact}
    (hf : ComputableInPolyTime f encIn (encList (encPair Spec.encFact encNat)))
    (hg : ComputableInPolyTime g encIn Spec.encFact) :
    ComputableInPolyTime (fun x => bagMu (f x) (g x)) encIn encNat := by
  unfold bagMu
  fun_prop

theorem headOf_poly (P : Program) : ComputableInPolyTime (headOf P) encEntry Spec.encFact := by
  unfold headOf headsOf instAtom encEntry
  fun_prop

theorem bodyOf_poly (P : Program) :
    ComputableInPolyTime (bodyOf P) encEntry (encList Spec.encFact) := by
  unfold bodyOf instAtom encEntry
  fun_prop

@[local fun_prop] theorem headOf_poly' (P : Program) {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Entry} (hf : ComputableInPolyTime f encIn encEntry) :
    ComputableInPolyTime (fun x => headOf P (f x)) encIn Spec.encFact :=
  (headOf_poly P).comp hf

@[local fun_prop] theorem bodyOf_poly' (P : Program) {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Entry} (hf : ComputableInPolyTime f encIn encEntry) :
    ComputableInPolyTime (fun x => bodyOf P (f x)) encIn (encList Spec.encFact) :=
  (bodyOf_poly P).comp hf

@[local fun_prop] theorem cnt_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Entry}
    (hf : ComputableInPolyTime f encIn encEntry) :
    ComputableInPolyTime (fun x => (f x).2.2) encIn encNat := by
  unfold encEntry at hf; fun_prop

@[local fun_prop] theorem idx_poly {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Entry}
    (hf : ComputableInPolyTime f encIn encEntry) :
    ComputableInPolyTime (fun x => (f x).1) encIn encNat := by
  unfold encEntry at hf; fun_prop

theorem validInput1 (P : Program) : ComputableInPolyTime
    (fun I : Instance => I.db.all (fun f => edbB P f.pred && decide (f.args.length = f.pred.arity)))
    Spec.encInstance encBool := by
  fun_prop

theorem validInput2 (R : Pred) : ComputableInPolyTime
    (fun I : Instance => decide (I.tuple.length = R.arity)) Spec.encInstance encBool := by
  fun_prop

theorem validInput3 : ComputableInPolyTime
    (fun I : Instance => I.tuple.all (fun c => inDomB I.db c)) Spec.encInstance encBool := by
  fun_prop

theorem validInput4 : ComputableInPolyTime
    (fun I : Instance => I.bag.all (fun q => decide (q.1 ∈ I.db) && !decide (q.2 = 0)))
    Spec.encInstance encBool := by
  fun_prop

theorem validInput5 : ComputableInPolyTime
    (fun I : Instance => I.bag.all (fun q => (I.bag.filter (fun q' => decide (q.1 = q'.1))).all
      (fun q' => decide (q.2 = q'.2)))) Spec.encInstance encBool := by
  fun_prop

theorem validInput_poly (P : Program) (R : Pred) :
    ComputableInPolyTime (validInput P R) Spec.encInstance encBool := by
  have h1 := validInput1 P
  have h2 := validInput2 R
  have h3 := validInput3
  have h4 := validInput4
  have h5 := validInput5
  unfold validInput
  fun_prop

theorem validEntries_poly (P : Program) : ComputableInPolyTime
    (fun p : Instance × List Entry => validEntries P p.1 p.2)
    (encPair Spec.encInstance encCert) encBool := by
  unfold validEntries encCert
  fun_prop

theorem ordStep1 (P : Program) (R : Pred) : ComputableInPolyTime
    (fun p : (Instance × List Entry) × (Entry × ℕ) => decide (headOf P p.2.1 = ⟨R, p.1.1.tuple⟩))
    (encPair (encPair Spec.encInstance encCert) (encPair encEntry encUnary)) encBool := by
  unfold encCert
  fun_prop

theorem ordStep2 (P : Program) : ComputableInPolyTime
    (fun p : (Instance × List Entry) × (Entry × ℕ) =>
      (p.1.2.take p.2.2).any (fun e' => decide (headOf P p.2.1 ∈ bodyOf P e')))
    (encPair (encPair Spec.encInstance encCert) (encPair encEntry encUnary)) encBool := by
  unfold encCert
  fun_prop

theorem ordStep_poly (P : Program) (R : Pred) : ComputableInPolyTime
    (fun p : (Instance × List Entry) × (Entry × ℕ) => ordStep P R p.1.1 p.1.2 p.2)
    (encPair (encPair Spec.encInstance encCert) (encPair encEntry encUnary)) encBool := by
  have h1 := ordStep1 P R
  have h2 := ordStep2 P
  unfold ordStep
  fun_prop

theorem ordered_poly (P : Program) (R : Pred) : ComputableInPolyTime
    (fun p : Instance × List Entry => ordered P R p.1 p.2)
    (encPair Spec.encInstance encCert) encBool := by
  have h := ordStep_poly P R
  unfold ordered encCert
  unfold encCert at h
  fun_prop

theorem outDeg_poly (P : Program) : ComputableInPolyTime
    (fun p : (Instance × List Entry) × Fact => outDeg P p.1.1 p.1.2 p.2)
    (encPair (encPair Spec.encInstance encCert) Spec.encFact) encNat := by
  unfold outDeg encCert
  fun_prop

theorem inDeg_poly (P : Program) (R : Pred) : ComputableInPolyTime
    (fun p : (Instance × List Entry) × Fact => inDeg P R p.1.1 p.1.2 p.2)
    (encPair (encPair Spec.encInstance encCert) Spec.encFact) encNat := by
  unfold inDeg encCert
  fun_prop

theorem relevant_poly (P : Program) (R : Pred) : ComputableInPolyTime
    (fun p : Instance × List Entry => relevant P R p.1 p.2)
    (encPair Spec.encInstance encCert) (encList Spec.encFact) := by
  unfold relevant encCert
  fun_prop

theorem balanced_poly (P : Program) (R : Pred) : ComputableInPolyTime
    (fun p : Instance × List Entry => balanced P R p.1 p.2)
    (encPair Spec.encInstance encCert) encBool := by
  have h1 := outDeg_poly P
  have h2 := inDeg_poly P R
  have h3 := relevant_poly P R
  unfold balanced
  fun_prop

theorem check_poly (P : Program) (R : Pred) : ComputableInPolyTime (check P R)
    (encPair Spec.encInstance encCert) encBool := by
  have h1 := (validInput_poly P R).comp (ComputableInPolyTime.fst Spec.encInstance encCert)
  have h2 := validEntries_poly P
  have h3 := ordered_poly P R
  have h4 := balanced_poly P R
  unfold check
  fun_prop

end Proof.Mem
