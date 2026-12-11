import Proof.Verifier
import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Polynomial-time primitives on terms and atoms
-/

open Turing.MultiTapeTM

namespace Problem

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem encAtom_eq (a : Atom) :
    Spec.encAtom a = encPair encNat (encList Spec.encTerm) (a.pred, a.args) := rfl

theorem pt_atomPair : ComputableInPolyTime (fun a : Atom => (a.pred, a.args)) Spec.encAtom
    (encPair encNat (encList Spec.encTerm)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem pt_atomMk : ComputableInPolyTime (fun p : ℕ × List Term => Atom.mk p.1 p.2)
    (encPair encNat (encList Spec.encTerm)) Spec.encAtom :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem pt_pred {f : γ → Atom} (hf : ComputableInPolyTime f encIn Spec.encAtom) :
    ComputableInPolyTime (fun x => (f x).pred) encIn encNat :=
  (ComputableInPolyTime.fst _ _).comp (pt_atomPair.comp hf)

@[fun_prop] theorem pt_args {f : γ → Atom} (hf : ComputableInPolyTime f encIn Spec.encAtom) :
    ComputableInPolyTime (fun x => (f x).args) encIn (encList Spec.encTerm) :=
  (ComputableInPolyTime.snd _ _).comp (pt_atomPair.comp hf)

@[fun_prop] theorem pt_mk {f : γ → ℕ} {g : γ → List Term}
    (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn (encList Spec.encTerm)) :
    ComputableInPolyTime (fun x => Atom.mk (f x) (g x)) encIn Spec.encAtom :=
  pt_atomMk.comp (hf.prod hg)

theorem isVarB_eq (t : Term) : t.isVarB = !((Spec.encTerm t).headD false) := by
  cases t <;> rfl

theorem pt_isVarB0 : ComputableInPolyTime Term.isVarB Spec.encTerm encBool := by
  have hbits : ComputableInPolyTime (fun t : Term => Spec.encTerm t) Spec.encTerm encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  obtain ⟨d, e, hD⟩ := (Decoder.bool).computable
  have h := ComputableInPolyTime.bool_not.comp (hD.computableInPolyTime.comp hbits)
  refine (h.of_enc_eq (encD := encBool) (g := Term.isVarB) fun t => ?_)
  simp only [Function.comp_apply, isVarB_eq]
  rfl

@[fun_prop] theorem pt_isVarB {f : γ → Term} (hf : ComputableInPolyTime f encIn Spec.encTerm) :
    ComputableInPolyTime (fun x => (f x).isVarB) encIn encBool :=
  pt_isVarB0.comp hf

/-- The renaming of a term into copy `c`. -/
def renT (c : ℕ) (t : Term) : Term := t.subst (fun v => .var (ren c v))

theorem renA_eq (c : ℕ) (a : Atom) : renA c a = ⟨a.pred, a.args.map (renT c)⟩ := rfl

theorem encNat_eq_bits (n : ℕ) : encNat n = n.bits := rfl

theorem encTerm_renT (c : ℕ) (t : Term) :
    Spec.encTerm (renT c t) = if t.isVarB then
      (false :: (List.replicate c true ++ [false, true])) ++ (Spec.encTerm t).tail
    else Spec.encTerm t := by
  cases t with
  | var v =>
    simp only [renT, Term.subst_var', Term.isVarB_var, if_true]
    show false :: encNat (ren c v) = _
    rw [encNat_eq_bits, bits_ren]
    simp
    rfl
  | const c' => rfl

theorem pt_renT0 (c : ℕ) : ComputableInPolyTime (renT c) Spec.encTerm Spec.encTerm := by
  have hbits : ComputableInPolyTime (fun t : Term => Spec.encTerm t) Spec.encTerm encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have htail : ComputableInPolyTime (fun t : Term => (Spec.encTerm t).tail) Spec.encTerm encBits :=
    Internal.DecoderWords.tail_degree.computableInPolyTime.comp hbits
  have happ : ComputableInPolyTime
      (fun t : Term => (false :: (List.replicate c true ++ [false, true])) ++ (Spec.encTerm t).tail)
      Spec.encTerm encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const _) htail
  have h := ComputableInPolyTime.ite' pt_isVarB0 happ hbits
  exact h.of_enc_eq fun t => by rw [encTerm_renT]; rfl

@[fun_prop] theorem pt_renT (c : ℕ) {f : γ → Term}
    (hf : ComputableInPolyTime f encIn Spec.encTerm) :
    ComputableInPolyTime (fun x => renT c (f x)) encIn Spec.encTerm :=
  (pt_renT0 c).comp hf

theorem pt_renA0 (c : ℕ) : ComputableInPolyTime (renA c) Spec.encAtom Spec.encAtom := by
  have : ComputableInPolyTime (fun a : Atom => Atom.mk a.pred (a.args.map (renT c)))
      Spec.encAtom Spec.encAtom := by
    fun_prop
  simpa only [← renA_eq] using this

@[fun_prop] theorem pt_renA (c : ℕ) {f : γ → Atom}
    (hf : ComputableInPolyTime f encIn Spec.encAtom) :
    ComputableInPolyTime (fun x => renA c (f x)) encIn Spec.encAtom :=
  (pt_renA0 c).comp hf

end Problem
