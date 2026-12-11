import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Instances as raw products

`Spec.enc` encodes an instance through the equivalences `Spec.opEquiv` and `Spec.instEquiv`. Here
instances are moved to and from the raw product type `RawInst` (operations as pairs
`(is a write, object)`), on which the library's polynomial-time rules apply directly. Both
translations leave the encoded word unchanged, so they are polynomial-time.
-/

namespace Proof

open Turing.MultiTapeTM

abbrev RawOp := Bool × ℕ
abbrev RawInst := List (List RawOp) × ℕ
abbrev encRawOp : RawOp ↪ List Bool := encPair encBool encNat
abbrev encRaw : RawInst ↪ List Bool := encPair (encList (encList encRawOp)) encNat

def toRaw (I : Problem.Instance) : RawInst := (I.txns.map (·.map Spec.opEquiv), I.k)

def ofRawOp (o : RawOp) : Problem.Operation := ⟨Spec.bitType o.1, o.2⟩

def fromRaw (r : RawInst) : Problem.Instance := ⟨r.1.map (·.map ofRawOp), r.2⟩

theorem encList_map {α β : Type} (e1 : α ↪ List Bool) (e2 : β ↪ List Bool) (f : α → β)
    (h : ∀ a, e2 (f a) = e1 a) (l : List α) : encList e2 (l.map f) = encList e1 l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList_cons, ih, h]

theorem encRaw_toRaw (I : Problem.Instance) : encRaw (toRaw I) = Spec.enc I := by
  show frame _ ++ _ = frame _ ++ _
  congr 2
  exact encList_map (encList Spec.encOp) (encList (encPair encBool encNat)) _
    (fun t => encList_map Spec.encOp (encPair encBool encNat) _ (fun o => rfl) t) _

theorem opEquiv_ofRawOp (o : RawOp) : Spec.opEquiv (ofRawOp o) = o := by
  obtain ⟨b, n⟩ := o
  cases b <;> rfl

theorem enc_fromRaw (r : RawInst) : Spec.enc (fromRaw r) = encRaw r := by
  show frame _ ++ _ = frame _ ++ _
  congr 2
  exact encList_map (encList (encPair encBool encNat)) (encList Spec.encOp) _
    (fun t => encList_map (encPair encBool encNat) Spec.encOp _
      (fun o => by
        show encPair encBool encNat (Spec.opEquiv (ofRawOp o)) = _
        rw [opEquiv_ofRawOp]) t) _

theorem toRaw_polyTime : ComputableInPolyTime toRaw Spec.enc encRaw :=
  ComputableInPolyTime.of_eq encRaw_toRaw

theorem fromRaw_polyTime : ComputableInPolyTime fromRaw encRaw Spec.enc :=
  ComputableInPolyTime.of_eq enc_fromRaw

end Proof
