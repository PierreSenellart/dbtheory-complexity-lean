import Proof.SubBits

open Turing.MultiTapeTM ComputableInPolyTime

namespace RawCheck
open Spec

abbrev encE : RawEntry ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encNat (encPair encNat encNat)))
abbrev encR : RawInstance ↪ List Bool := encPair encUnary (encList encE)
abbrev encRW : RawInstance × List Bool ↪ List Bool := encPair encR encBits

def entryOK (e : RawEntry) : Bool :=
  subBits e.1 e.2.1 && decide (1 ≤ e.2.2.1) && decide (1 ≤ e.2.2.2.2)

theorem entryOK_poly : ComputableInPolyTime entryOK encE encBool := by
  unfold entryOK
  have p1 : ComputableInPolyTime (fun e : RawEntry => e.1) encE encBits := fst _ _
  have p2 : ComputableInPolyTime (fun e : RawEntry => e.2.1) encE encBits := (snd _ _).fst'
  have p3 : ComputableInPolyTime (fun e : RawEntry => e.2.2.1) encE encNat := (snd _ _).snd'.fst'
  have p5 : ComputableInPolyTime (fun e : RawEntry => e.2.2.2.2) encE encNat :=
    (snd _ _).snd'.snd'.snd'
  exact bool_and' (bool_and' (subBits' p1 p2) (binary_le' (const 1) p3)) (binary_le' (const 1) p5)

def key (e : RawEntry) : List Bool × List Bool × ℕ := (e.1, e.2.1, e.2.2.1)

theorem key_poly : ComputableInPolyTime key encE (encPair encBits (encPair encBits encNat)) := by
  unfold key; fun_prop

def wf (r : RawInstance) : Bool :=
  r.2.all entryOK && decide (r.2.map key).Nodup

theorem wf_poly : ComputableInPolyTime wf encR encBool := by
  unfold wf
  have h1 : ComputableInPolyTime (fun r : RawInstance => r.2.all entryOK) encR encBool :=
    allWithInput (by fun_prop) (entryOK_poly.comp (by fun_prop))
  have h2 : ComputableInPolyTime (fun r : RawInstance => decide (r.2.map key).Nodup) encR encBool :=
    decide_nodup (mapWithInput (by fun_prop) (key_poly.comp (by fun_prop)))
  exact bool_and' h1 h2

end RawCheck

namespace RawCheck
open Spec

def vec (p : RawInstance × List Bool) : List Bool := (p.2 ++ List.replicate p.1.1 false).take p.1.1

theorem vec_poly : ComputableInPolyTime vec encRW encBits := by
  unfold vec
  have hn : ComputableInPolyTime (fun p : RawInstance × List Bool => p.1.1) encRW encUnary :=
    (fst _ _).fst'
  exact bitsTakeWithInput (bitsAppend (snd _ _) ((bitsReplicate false).comp hn)) hn

def hits (v : List Bool) (e : RawEntry) : Bool := subBits e.1 v && !subBits e.2.1 v

def bigQ (r : RawInstance) : ℕ := (r.2.map fun e => e.2.2.2.2).prod

theorem bigQ_poly : ComputableInPolyTime bigQ encR encNat := by
  unfold bigQ
  exact binary_prod.comp (mapWithInput (by fun_prop) ((snd _ _).snd'.snd'.snd'.snd'))

def term (Q : ℕ) (e : RawEntry) : ℕ := e.2.2.2.1 * (Q / e.2.2.2.2)

def sumV (p : RawInstance × List Bool) : ℕ :=
  ((p.1.2.filter (hits (vec p))).map (term (bigQ p.1))).sum

theorem sumV_poly : ComputableInPolyTime sumV encRW encNat := by
  unfold sumV
  have hl : ComputableInPolyTime (fun p : RawInstance × List Bool => p.1.2) encRW (encList encE) :=
    (fst _ _).snd'
  have hf : ComputableInPolyTime (fun p : RawInstance × List Bool => p.1.2.filter (hits (vec p)))
      encRW (encList encE) := by
    refine filterWithInput hl ?_
    unfold hits
    have hv : ComputableInPolyTime (fun q : (RawInstance × List Bool) × RawEntry => vec q.1)
        (encPair encRW encE) encBits := vec_poly.comp (fst _ _)
    exact bool_and' (subBits' (snd _ _).fst' hv)
      (bool_not.comp (subBits' (snd _ _).snd'.fst' hv))
  refine binary_sum.comp (mapWithInput hf ?_)
  unfold term
  have hQ : ComputableInPolyTime (fun q : (RawInstance × List Bool) × RawEntry => bigQ q.1.1)
        (encPair encRW encE) encNat := bigQ_poly.comp (fst _ _).fst'
  exact binary_mul' (snd _ _).snd'.snd'.snd'.fst' (binary_div' hQ (snd _ _).snd'.snd'.snd'.snd')

def check (p : RawInstance × List Bool) : Bool :=
  wf p.1 && (vec p).any (fun b => !b) && decide (sumV p < bigQ p.1)

theorem check_poly : ComputableInPolyTime check encRW encBool := by
  unfold check
  exact bool_and' (bool_and' (wf_poly.comp (fst _ _))
    (bitsAnyWithInput vec_poly (bool_not.comp (snd _ _))))
    (binary_lt' sumV_poly (bigQ_poly.comp (fst _ _)))

end RawCheck
