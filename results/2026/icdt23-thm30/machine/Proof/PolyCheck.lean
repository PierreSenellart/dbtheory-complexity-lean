import Proof.PolyUnify

/-!
# Polynomial time of the verifier
-/

open Turing.MultiTapeTM

namespace Problem

local notation "ET" => Spec.encTerm
local notation "EA" => Spec.encAtom

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem pt_unifyL' {T : γ → List Term} {E : γ → List (Term × Term)}
    (hT : ComputableInPolyTime T encIn (encList ET))
    (hE : ComputableInPolyTime E encIn (encList (encPair ET ET))) :
    ComputableInPolyTime (fun x => unifyL (T x) (E x)) encIn (encPair encBool (encList ET)) := by
  have h := ComputableInPolyTime.comp pt_unifyL (ComputableInPolyTime.prod hT hE)
  exact h

theorem pt_renT2 : ComputableInPolyTime (fun p : ℕ × Term => renT p.1 p.2)
    (encPair encUnary ET) ET := by
  have hbits : ComputableInPolyTime (fun p : ℕ × Term => ET p.2) (encPair encUnary ET) encBits :=
    (ComputableInPolyTime.of_eq (encIn := ET) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.snd _ _)
  have htail : ComputableInPolyTime (fun p : ℕ × Term => (ET p.2).tail) (encPair encUnary ET)
      encBits :=
    Internal.DecoderWords.tail_degree.computableInPolyTime.comp hbits
  have hrep : ComputableInPolyTime (fun p : ℕ × Term => List.replicate p.1 true)
      (encPair encUnary ET) encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp (ComputableInPolyTime.fst _ _)
  have hpre : ComputableInPolyTime
      (fun p : ℕ × Term => [false] ++ (List.replicate p.1 true ++ [false, true]))
      (encPair encUnary ET) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const _)
      (ComputableInPolyTime.bitsAppend hrep (ComputableInPolyTime.const _))
  have happ := ComputableInPolyTime.bitsAppend hpre htail
  have hvar : ComputableInPolyTime (fun p : ℕ × Term => p.2.isVarB) (encPair encUnary ET)
      encBool := pt_isVarB (ComputableInPolyTime.snd _ _)
  have h := ComputableInPolyTime.ite' hvar happ hbits
  exact h.of_enc_eq fun p => by rw [encTerm_renT]; rfl

@[fun_prop] theorem pt_renT2' {c : γ → ℕ} {t : γ → Term}
    (hc : ComputableInPolyTime c encIn encUnary) (ht : ComputableInPolyTime t encIn ET) :
    ComputableInPolyTime (fun x => renT (c x) (t x)) encIn ET := by
  have h := ComputableInPolyTime.comp pt_renT2 (ComputableInPolyTime.prod hc ht)
  exact h

theorem pt_renA2 : ComputableInPolyTime (fun p : ℕ × Atom => renA p.1 p.2)
    (encPair encUnary EA) EA := by
  have : ComputableInPolyTime (fun p : ℕ × Atom => Atom.mk p.2.pred (p.2.args.map (renT p.1)))
      (encPair encUnary EA) EA := by
    fun_prop
  simpa only [← renA_eq] using this

@[fun_prop] theorem pt_renA2' {c : γ → ℕ} {a : γ → Atom}
    (hc : ComputableInPolyTime c encIn encUnary) (ha : ComputableInPolyTime a encIn EA) :
    ComputableInPolyTime (fun x => renA (c x) (a x)) encIn EA := by
  have h := ComputableInPolyTime.comp pt_renA2 (ComputableInPolyTime.prod hc ha)
  exact h

/-- Encoding of the inputs of the unfolding: `((Pl, n), Sl)`. -/
abbrev encUIn : (List Atom × Atom) × List (Atom × ℕ) ↪ List Bool :=
  encPair (encPair (encList EA) EA) (encList (encPair EA encUnary))

theorem pt_ubody : ComputableInPolyTime (fun x : (List Atom × Atom) × List (Atom × ℕ) =>
    ubody x.1.1 x.2) encUIn (encList EA) := by
  unfold ubody
  fun_prop

theorem pt_ueqs : ComputableInPolyTime (fun x : (List Atom × Atom) × List (Atom × ℕ) =>
    ueqs x.1.2 x.2) encUIn (encList (encPair ET ET)) := by
  unfold ueqs
  fun_prop

@[fun_prop] theorem pt_ubody' {Pl : γ → List Atom} {Sl : γ → List (Atom × ℕ)}
    (hP : ComputableInPolyTime Pl encIn (encList EA))
    (hS : ComputableInPolyTime Sl encIn (encList (encPair EA encUnary))) :
    ComputableInPolyTime (fun x => ubody (Pl x) (Sl x)) encIn (encList EA) := by
  have h := ComputableInPolyTime.comp pt_ubody
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hP (ComputableInPolyTime.const default)) hS)
  exact h

@[fun_prop] theorem pt_ueqs' {n : γ → Atom} {Sl : γ → List (Atom × ℕ)}
    (hn : ComputableInPolyTime n encIn EA)
    (hS : ComputableInPolyTime Sl encIn (encList (encPair EA encUnary))) :
    ComputableInPolyTime (fun x => ueqs (n x) (Sl x)) encIn (encList (encPair ET ET)) := by
  have h := ComputableInPolyTime.comp pt_ueqs
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod (ComputableInPolyTime.const []) hn) hS)
  exact h

theorem pt_termsOf : ComputableInPolyTime (fun x : List Atom × List (Term × Term) =>
    termsOf x.1 x.2) (encPair (encList EA) (encList (encPair ET ET))) (encList ET) := by
  unfold termsOf
  fun_prop

@[fun_prop] theorem pt_termsOf' {B : γ → List Atom} {E : γ → List (Term × Term)}
    (hB : ComputableInPolyTime B encIn (encList EA))
    (hE : ComputableInPolyTime E encIn (encList (encPair ET ET))) :
    ComputableInPolyTime (fun x => termsOf (B x) (E x)) encIn (encList ET) := by
  have h := ComputableInPolyTime.comp pt_termsOf (ComputableInPolyTime.prod hB hE)
  exact h

theorem pt_applyImg : ComputableInPolyTime (fun x : (List Term × List Term) × Atom =>
    applyImg x.1.1 x.1.2 x.2) (encPair (encPair (encList ET) (encList ET)) EA) EA := by
  unfold applyImg
  fun_prop

@[fun_prop] theorem pt_applyImg' {T st : γ → List Term} {a : γ → Atom}
    (hT : ComputableInPolyTime T encIn (encList ET))
    (hst : ComputableInPolyTime st encIn (encList ET))
    (ha : ComputableInPolyTime a encIn EA) :
    ComputableInPolyTime (fun x => applyImg (T x) (st x) (a x)) encIn EA := by
  have h := ComputableInPolyTime.comp pt_applyImg
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hT hst) ha)
  exact h

theorem pt_okB : ComputableInPolyTime (fun x : Atom × List (Atom × ℕ) => okB x.1 x.2)
    (encPair EA (encList (encPair EA encUnary))) encBool := by
  unfold okB
  fun_prop

@[fun_prop] theorem pt_okB' {n : γ → Atom} {Sl : γ → List (Atom × ℕ)}
    (hn : ComputableInPolyTime n encIn EA)
    (hS : ComputableInPolyTime Sl encIn (encList (encPair EA encUnary))) :
    ComputableInPolyTime (fun x => okB (n x) (Sl x)) encIn encBool := by
  have h := ComputableInPolyTime.comp pt_okB (ComputableInPolyTime.prod hn hS)
  exact h

theorem pt_uhead : ComputableInPolyTime uhead EA EA := by
  unfold uhead
  fun_prop

@[fun_prop] theorem pt_uhead' {n : γ → Atom} (hn : ComputableInPolyTime n encIn EA) :
    ComputableInPolyTime (fun x => uhead (n x)) encIn EA := by
  have h := ComputableInPolyTime.comp pt_uhead hn
  exact h

/-- Encoding of the output of the unfolding. -/
abbrev encUOut : Bool × List Atom × Atom ↪ List Bool :=
  encPair encBool (encPair (encList EA) EA)

theorem pt_unfoldB : ComputableInPolyTime (fun x : (List Atom × Atom) × List (Atom × ℕ) =>
    unfoldB x.1.1 x.1.2 x.2) encUIn encUOut := by
  unfold unfoldB
  dsimp only
  fun_prop

@[fun_prop] theorem pt_unfoldB' {Pl : γ → List Atom} {n : γ → Atom} {Sl : γ → List (Atom × ℕ)}
    (hP : ComputableInPolyTime Pl encIn (encList EA)) (hn : ComputableInPolyTime n encIn EA)
    (hS : ComputableInPolyTime Sl encIn (encList (encPair EA encUnary))) :
    ComputableInPolyTime (fun x => unfoldB (Pl x) (n x) (Sl x)) encIn encUOut := by
  have h := ComputableInPolyTime.comp pt_unfoldB
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod hP hn) hS)
  exact h

theorem pt_lookupW : ComputableInPolyTime (fun x : List (Term × Term) × Term => lookupW x.1 x.2)
    (encPair (encList (encPair ET ET)) ET) ET := by
  unfold lookupW
  fun_prop

@[fun_prop] theorem pt_lookupW' {W : γ → List (Term × Term)} {t : γ → Term}
    (hW : ComputableInPolyTime W encIn (encList (encPair ET ET)))
    (ht : ComputableInPolyTime t encIn ET) :
    ComputableInPolyTime (fun x => lookupW (W x) (t x)) encIn ET := by
  have h := ComputableInPolyTime.comp pt_lookupW (ComputableInPolyTime.prod hW ht)
  exact h

theorem pt_substW : ComputableInPolyTime (fun x : List (Term × Term) × Atom => substW x.1 x.2)
    (encPair (encList (encPair ET ET)) EA) EA := by
  unfold substW
  fun_prop

@[fun_prop] theorem pt_substW' {W : γ → List (Term × Term)} {a : γ → Atom}
    (hW : ComputableInPolyTime W encIn (encList (encPair ET ET)))
    (ha : ComputableInPolyTime a encIn EA) :
    ComputableInPolyTime (fun x => substW (W x) (a x)) encIn EA := by
  have h := ComputableInPolyTime.comp pt_substW (ComputableInPolyTime.prod hW ha)
  exact h

theorem pt_goodB : ComputableInPolyTime
    (fun x : ((List Atom × Atom) × List (Atom × ℕ)) × List (Term × Term) =>
      goodB x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encPair encUIn (encList (encPair ET ET))) encBool := by
  unfold goodB
  dsimp only
  fun_prop

@[fun_prop] theorem pt_goodB' {Pl : γ → List Atom} {n : γ → Atom} {Sl : γ → List (Atom × ℕ)}
    {W : γ → List (Term × Term)}
    (hP : ComputableInPolyTime Pl encIn (encList EA)) (hn : ComputableInPolyTime n encIn EA)
    (hS : ComputableInPolyTime Sl encIn (encList (encPair EA encUnary)))
    (hW : ComputableInPolyTime W encIn (encList (encPair ET ET))) :
    ComputableInPolyTime (fun x => goodB (Pl x) (n x) (Sl x) (W x)) encIn encBool := by
  have h := ComputableInPolyTime.comp pt_goodB
    (ComputableInPolyTime.prod (ComputableInPolyTime.prod (ComputableInPolyTime.prod hP hn) hS) hW)
  exact h

end Problem
