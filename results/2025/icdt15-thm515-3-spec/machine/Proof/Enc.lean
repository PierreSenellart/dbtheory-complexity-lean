import Spec
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time certificates for the constructors and projections of the problem's types
-/

namespace Enc

open Turing.MultiTapeTM Problem Spec

theorem atom_split : ComputableInPolyTime (fun f : Atom => (f.rel, f.args)) encAtom
    (encPair encNat (encList encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem atom_mk : ComputableInPolyTime (fun p : ℕ × List ℕ => Atom.mk p.1 p.2)
    (encPair encNat (encList encNat)) encAtom :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem atom_rel : ComputableInPolyTime Atom.rel encAtom encNat :=
  (ComputableInPolyTime.fst _ _).comp atom_split

@[fun_prop] theorem atom_args : ComputableInPolyTime Atom.args encAtom (encList encNat) :=
  (ComputableInPolyTime.snd _ _).comp atom_split

theorem cq_split : ComputableInPolyTime (fun q : CQ => (q.head, q.body)) encCQ
    (encPair (encList encNat) (encList encAtom)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem cq_mk : ComputableInPolyTime (fun p : List ℕ × List Atom => CQ.mk p.1 p.2)
    (encPair (encList encNat) (encList encAtom)) encCQ :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem cq_head : ComputableInPolyTime CQ.head encCQ (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp cq_split

@[fun_prop] theorem cq_body : ComputableInPolyTime CQ.body encCQ (encList encAtom) :=
  (ComputableInPolyTime.snd _ _).comp cq_split

theorem ex_split : ComputableInPolyTime (fun e : DataExample => (e.facts, e.tuple)) encDataExample
    (encPair (encList encAtom) (encList encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem ex_mk : ComputableInPolyTime
    (fun p : List Atom × List ℕ => DataExample.mk p.1 p.2)
    (encPair (encList encAtom) (encList encNat)) encDataExample :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem ex_facts : ComputableInPolyTime DataExample.facts encDataExample
    (encList encAtom) :=
  (ComputableInPolyTime.fst _ _).comp ex_split

@[fun_prop] theorem ex_tuple : ComputableInPolyTime DataExample.tuple encDataExample
    (encList encNat) :=
  (ComputableInPolyTime.snd _ _).comp ex_split

theorem inst_split : ComputableInPolyTime (fun x : Instance => (x.query, x.pos, x.neg, x.candidate))
    enc (encPair encCQ (encPair (encList encDataExample)
      (encPair (encList encDataExample) encCQ))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem inst_mk : ComputableInPolyTime
    (fun p : CQ × List DataExample × List DataExample × CQ => Instance.mk p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encCQ (encPair (encList encDataExample) (encPair (encList encDataExample) encCQ)))
    enc :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop] theorem inst_query : ComputableInPolyTime Instance.query enc encCQ :=
  (ComputableInPolyTime.fst _ _).comp inst_split

@[fun_prop] theorem inst_pos : ComputableInPolyTime Instance.pos enc (encList encDataExample) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp inst_split)

@[fun_prop] theorem inst_neg : ComputableInPolyTime Instance.neg enc (encList encDataExample) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp inst_split))

@[fun_prop] theorem inst_candidate : ComputableInPolyTime Instance.candidate enc encCQ :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp inst_split))

end Enc
