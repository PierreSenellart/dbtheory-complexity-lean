import Spec
import Proof.HardU
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# Raw representation of instances

Instances are encoded by `Spec.enc` exactly as the corresponding nested tuples of naturals and
lists (`RawInst`) are encoded by the library's pair and list encodings.
-/

namespace Problem

open Turing.MultiTapeTM

abbrev encRA : RA ↪ List Bool := encPair encNat (encList encNat)
abbrev RawCQ := List ℕ × List RA
abbrev encRawCQ : RawCQ ↪ List Bool := encPair (encList encNat) (encList encRA)
abbrev RawEx := List RA × List ℕ
abbrev encRawEx : RawEx ↪ List Bool := encPair (encList encRA) (encList encNat)
abbrev RawInst := RawCQ × List RawEx × List RawEx × RawCQ
abbrev encRawInst : RawInst ↪ List Bool :=
  encPair encRawCQ (encPair (encList encRawEx) (encPair (encList encRawEx) encRawCQ))

def atomRaw (a : Atom) : RA := (a.rel, a.args)
def cqRaw (q : CQ) : RawCQ := (q.head, q.body.map atomRaw)
def exRaw (e : DataExample) : RawEx := (e.facts.map atomRaw, e.tuple)
def instRaw (x : Instance) : RawInst :=
  (cqRaw x.query, x.pos.map exRaw, x.neg.map exRaw, cqRaw x.candidate)

def cqOf (r : RawCQ) : CQ := ⟨r.1, r.2.map toAtom⟩
def exOf (r : RawEx) : DataExample := ⟨r.1.map toAtom, r.2⟩
def instOf (r : RawInst) : Instance := ⟨cqOf r.1, r.2.1.map exOf, r.2.2.1.map exOf, cqOf r.2.2.2⟩

@[simp] lemma toAtom_atomRaw (a : Atom) : toAtom (atomRaw a) = a := rfl
@[simp] lemma atomRaw_toAtom (a : RA) : atomRaw (toAtom a) = a := rfl

lemma instOf_instRaw (x : Instance) : instOf (instRaw x) = x := by
  obtain ⟨⟨h, b⟩, p, n, ⟨h', b'⟩⟩ := x
  simp [instOf, instRaw, cqOf, cqRaw, exOf, exRaw, List.map_map, Function.comp_def]

lemma encList_map {α β : Type} (e : α ↪ List Bool) (e' : β ↪ List Bool) (f : α → β)
    (h : ∀ a, e' (f a) = e a) (l : List α) : encList e' (l.map f) = encList e l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList_cons, ih, h]

lemma encAtom_eq (a : Atom) : Spec.encAtom a = encRA (atomRaw a) := rfl

lemma encCQ_eq (q : CQ) : Spec.encCQ q = encRawCQ (cqRaw q) := by
  change encPair (encList encNat) (encList Spec.encAtom) (q.head, q.body) =
    encPair (encList encNat) (encList encRA) (q.head, q.body.map atomRaw)
  simp only [encPair_apply, encList_map Spec.encAtom encRA atomRaw (fun a => rfl)]

lemma encEx_eq (e : DataExample) : Spec.encEx e = encRawEx (exRaw e) := by
  change encPair (encList Spec.encAtom) (encList encNat) (e.facts, e.tuple) =
    encPair (encList encRA) (encList encNat) (e.facts.map atomRaw, e.tuple)
  simp only [encPair_apply, encList_map Spec.encAtom encRA atomRaw (fun a => rfl)]

lemma enc_eq (x : Instance) : Spec.enc x = encRawInst (instRaw x) := by
  change encPair Spec.encCQ (encPair (encList Spec.encEx)
      (encPair (encList Spec.encEx) Spec.encCQ)) (x.query, x.pos, x.neg, x.candidate) = _
  simp only [encPair_apply, instRaw, encCQ_eq,
    encList_map Spec.encEx encRawEx exRaw (fun e => (encEx_eq e).symm)]

lemma enc_instOf (r : RawInst) : Spec.enc (instOf r) = encRawInst r := by
  rw [enc_eq]
  congr 1
  obtain ⟨⟨h, b⟩, p, n, ⟨h', b'⟩⟩ := r
  simp [instOf, instRaw, cqOf, cqRaw, exOf, exRaw, List.map_map, Function.comp_def]

theorem instRaw_polyTime : ComputableInPolyTime instRaw Spec.enc encRawInst :=
  ComputableInPolyTime.of_eq fun x => (enc_eq x).symm

theorem instOf_polyTime : ComputableInPolyTime instOf encRawInst Spec.enc :=
  ComputableInPolyTime.of_eq fun r => enc_instOf r

end Problem
