import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-! Bridging rules: polynomial-time certificates for the projections and constructors of
`Problem.Term`, `Problem.Atom` and `Problem.Instance` under the encodings of `Spec`. -/

open Turing.MultiTapeTM

namespace Proof
open Problem Spec

/-- Inverse of `Spec.termToSum`. -/
def ofSum : ℕ ⊕ ℕ → Term
  | .inl c => .const c
  | .inr v => .var v

@[simp] theorem termToSum_ofSum (s : ℕ ⊕ ℕ) : termToSum (ofSum s) = s := by
  cases s <;> rfl

@[simp] theorem ofSum_termToSum (t : Term) : ofSum (termToSum t) = t := by
  cases t <;> rfl

/-- Inverse of `Spec.atomToPair`. -/
def ofPair (p : ℕ × List Term) : Atom := ⟨p.1, p.2⟩

/-- Inverse of `Spec.toFields`. -/
def ofFields (x : Fields) : Instance := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

theorem encTerm_apply (t : Term) : encTerm t = encSum encNat encNat (termToSum t) := rfl
theorem encAtom_apply (a : Atom) :
    encAtom a = encPair encNat (encList encTerm) (atomToPair a) := rfl

@[fun_prop] theorem termToSum_poly :
    ComputableInPolyTime termToSum encTerm (encSum encNat encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem ofSum_poly :
    ComputableInPolyTime ofSum (encSum encNat encNat) encTerm :=
  ComputableInPolyTime.of_eq fun s => by rw [encTerm_apply, termToSum_ofSum]

@[fun_prop] theorem atomToPair_poly :
    ComputableInPolyTime atomToPair encAtom (encPair encNat (encList encTerm)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem ofPair_poly :
    ComputableInPolyTime ofPair (encPair encNat (encList encTerm)) encAtom :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem atom_pred_poly : ComputableInPolyTime Atom.pred encAtom encNat := by
  have : Atom.pred = fun a => (atomToPair a).1 := rfl
  rw [this]; fun_prop

@[fun_prop] theorem atom_args_poly : ComputableInPolyTime Atom.args encAtom (encList encTerm) := by
  have : Atom.args = fun a => (atomToPair a).2 := rfl
  rw [this]; fun_prop

@[fun_prop] theorem toFields_poly : ComputableInPolyTime toFields enc
    (encPair (encList (encPair encNat encNat))
    (encPair (encList encNat)
      (encPair (encList encAtom)
        (encPair (encList encTermPair)
          (encPair (encList encTermPair) (encList (encList encAtom))))))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem ofFields_poly : ComputableInPolyTime ofFields
    (encPair (encList (encPair encNat encNat))
    (encPair (encList encNat)
      (encPair (encList encAtom)
        (encPair (encList encTermPair)
          (encPair (encList encTermPair) (encList (encList encAtom))))))) enc :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem isLeft_poly :
    ComputableInPolyTime (Sum.isLeft (α := ℕ) (β := ℕ)) (encSum encNat encNat) encBool :=
  (ComputableInO.isLeft_deg encNat encNat).computableInPolyTime

@[fun_prop] theorem schema_poly : ComputableInPolyTime Instance.schema enc
    (encList (encPair encNat encNat)) := by
  have : Instance.schema = fun q => (toFields q).1 := rfl
  rw [this]; fun_prop
@[fun_prop] theorem answer_poly : ComputableInPolyTime Instance.answer enc (encList encNat) := by
  have : Instance.answer = fun q => (toFields q).2.1 := rfl
  rw [this]; fun_prop
@[fun_prop] theorem posAtoms_poly : ComputableInPolyTime Instance.posAtoms enc
    (encList encAtom) := by
  have : Instance.posAtoms = fun q => (toFields q).2.2.1 := rfl
  rw [this]; fun_prop
@[fun_prop] theorem eqs_poly : ComputableInPolyTime Instance.eqs enc (encList encTermPair) := by
  have : Instance.eqs = fun q => (toFields q).2.2.2.1 := rfl
  rw [this]; fun_prop
@[fun_prop] theorem neqs_poly : ComputableInPolyTime Instance.neqs enc (encList encTermPair) := by
  have : Instance.neqs = fun q => (toFields q).2.2.2.2.1 := rfl
  rw [this]; fun_prop
@[fun_prop] theorem negConj_poly : ComputableInPolyTime Instance.negConj enc
    (encList (encList encAtom)) := by
  have : Instance.negConj = fun q => (toFields q).2.2.2.2.2 := rfl
  rw [this]; fun_prop

end Proof
