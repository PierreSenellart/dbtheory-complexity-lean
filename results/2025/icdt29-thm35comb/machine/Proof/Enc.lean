import Spec
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-time constructors for the encodings of `Spec`

The encodings `Spec.encSym`, `Spec.encAtom`, `Spec.encRule`, `Spec.encProgram` and `Spec.enc` agree
bit for bit with library encodings of sums and framed tuples, so certificates transfer along
`ComputableInPolyTime.of_enc_eq`.
-/

open Turing.MultiTapeTM Problem

namespace ProofEnc

variable {γ : Type} {encIn : γ ↪ List Bool}

/-! ### Output constructors -/

@[fun_prop]
theorem polyTime_symTerm {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => Sym.term (f x)) encIn Spec.encSym :=
  ((ComputableInPolyTime.sumInl encNat encNat).comp hf).of_enc_eq fun _ => rfl

@[fun_prop]
theorem polyTime_symVar {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => Sym.var (f x)) encIn Spec.encSym :=
  ((ComputableInPolyTime.sumInr encNat encNat).comp hf).of_enc_eq fun _ => rfl

@[fun_prop]
theorem polyTime_atomEq {f : γ → ℕ} {g : γ → Pattern}
    (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn (encList Spec.encSym)) :
    ComputableInPolyTime (fun x => Atom.eq (f x) (g x)) encIn Spec.encAtom :=
  ((ComputableInPolyTime.sumInl (encPair encNat (encList Spec.encSym))
    (encPair encNat (encList encNat))).comp (hf.prod hg)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem polyTime_atomRel {f : γ → ℕ} {g : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn (encList encNat)) :
    ComputableInPolyTime (fun x => Atom.rel (f x) (g x)) encIn Spec.encAtom :=
  ((ComputableInPolyTime.sumInr (encPair encNat (encList Spec.encSym))
    (encPair encNat (encList encNat))).comp (hf.prod hg)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem polyTime_ruleMk {f : γ → ℕ} {g : γ → List ℕ} {h : γ → List Atom}
    (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn (encList encNat))
    (hh : ComputableInPolyTime h encIn (encList Spec.encAtom)) :
    ComputableInPolyTime (fun x => Rule.mk (f x) (g x) (h x)) encIn Spec.encRule :=
  (hf.prod (hg.prod hh)).of_enc_eq fun _ => rfl

@[fun_prop]
theorem polyTime_programMk {u : γ → ℕ} {rs : γ → List (ℕ × ℕ)} {a : γ → ℕ} {rl : γ → List Rule}
    (hu : ComputableInPolyTime u encIn encNat)
    (hrs : ComputableInPolyTime rs encIn (encList (encPair encNat encNat)))
    (ha : ComputableInPolyTime a encIn encNat)
    (hrl : ComputableInPolyTime rl encIn (encList Spec.encRule)) :
    ComputableInPolyTime (fun x => Program.mk (u x) (rs x) (a x) (rl x)) encIn Spec.encProgram :=
  (hu.prod (hrs.prod (ha.prod hrl))).of_enc_eq fun _ => rfl

@[fun_prop]
theorem polyTime_instanceMk {p : γ → Program} {w : γ → Word}
    (hp : ComputableInPolyTime p encIn Spec.encProgram)
    (hw : ComputableInPolyTime w encIn (encList encNat)) :
    ComputableInPolyTime (fun x => Instance.mk (p x) (w x)) encIn Spec.enc :=
  (hp.prod hw).of_enc_eq fun _ => rfl

end ProofEnc
