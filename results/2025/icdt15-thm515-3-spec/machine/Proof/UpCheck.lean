import Proof.UpPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# Polynomial-time Boolean checks for the syntactic conditions
-/

namespace Up

open Problem Turing.MultiTapeTM Spec Cslib.Complexity ComputableInPolyTime

def safeB (r : CQ) : Bool := r.head.all (fun v => r.body.any (fun f => f.args.contains v))

lemma safeB_iff (r : CQ) : safeB r = true ↔ r.Safe := by
  simp [safeB, CQ.Safe]

def sigL (f : Atom) : ℕ × ℕ := (f.rel, f.args.length)

lemma sigL_eq (f : Atom) : sigL f = f.sig := rfl

def inLB (S : List (ℕ × ℕ)) (k : ℕ) (r : CQ) : Bool :=
  (r.head.length == k) && decide r.head.Nodup && safeB r && r.body.all (fun f => S.contains (sigL f))

lemma inLB_iff (S : List (ℕ × ℕ)) (k : ℕ) (r : CQ) : inLB S k r = true ↔ InLanguage S k r := by
  simp [inLB, InLanguage, safeB_iff, CQ.HeadNodup, sigL_eq, and_assoc]

def schemaL (q : CQ) (pos neg : List DataExample) : List (ℕ × ℕ) :=
  q.body.map sigL ++ (pos ++ neg).flatMap (fun e => e.facts.map sigL)

lemma schemaL_eq (q : CQ) (pos neg : List DataExample) : schemaL q pos neg = schema q pos neg := rfl

def arityB (l : List Atom) : Bool :=
  l.all (fun f => l.all (fun g => f.rel != g.rel || f.args.length == g.args.length))

def wfB (x : Instance) : Bool :=
  safeB x.query && decide x.query.head.Nodup && safeB x.candidate &&
    decide x.candidate.head.Nodup && (x.candidate.head.length == x.query.head.length) &&
    (x.pos ++ x.neg).all (fun e => e.tuple.length == x.query.head.length) &&
    arityB (x.query.body ++ x.candidate.body ++ (x.pos ++ x.neg).flatMap DataExample.facts)

lemma wfB_iff (x : Instance) : wfB x = true ↔ WellFormed x := by
  simp only [wfB, arityB, Bool.and_eq_true, safeB_iff, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, WellFormed, allAtoms, CQ.HeadNodup]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, h2, h3, h4, h5, h6, fun f hf g hg e => ?_⟩
    rcases h7 f hf g hg with h | h
    · exact absurd e h
    · exact h
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, fun f hf g hg => ?_⟩
    by_cases e : f.rel = g.rel
    · exact .inr (h7 f hf g hg e)
    · exact .inl e

@[fun_prop] theorem safeB_pt : ComputableInPolyTime safeB encCQ encBool := by
  unfold safeB; polytime

@[fun_prop] theorem sigL_pt : ComputableInPolyTime sigL encAtom (encPair encNat encNat) := by
  unfold sigL; polytime

@[fun_prop] theorem schemaL_pt : ComputableInPolyTime
    (fun x : Instance => schemaL x.query x.pos x.neg) enc (encList (encPair encNat encNat)) := by
  unfold schemaL; polytime

theorem inLB_pt : ComputableInPolyTime (fun z : List (ℕ × ℕ) × ℕ × CQ => inLB z.1 z.2.1 z.2.2)
    (encPair (encList (encPair encNat encNat)) (encPair encNat encCQ)) encBool := by
  have hr : ComputableInPolyTime (fun z : List (ℕ × ℕ) × ℕ × CQ => z.2.2)
      (encPair (encList (encPair encNat encNat)) (encPair encNat encCQ)) encCQ := by polytime
  have hB := (decide_nodup (encA := encNat) (encIn := encCQ) (list := CQ.head) (by fun_prop)).comp hr
  have hC := safeB_pt.comp hr
  have hA : ComputableInPolyTime (fun z : List (ℕ × ℕ) × ℕ × CQ => z.2.2.head.length == z.2.1)
      (encPair (encList (encPair encNat encNat)) (encPair encNat encCQ)) encBool := by polytime
  have hD : ComputableInPolyTime (fun z : List (ℕ × ℕ) × ℕ × CQ =>
      z.2.2.body.all fun f => z.1.contains (sigL f))
      (encPair (encList (encPair encNat encNat)) (encPair encNat encCQ)) encBool := by polytime
  exact bool_and' (bool_and' (bool_and' hA hB) hC) hD

theorem wfB_pt : ComputableInPolyTime wfB enc encBool := by
  have h1 := (decide_nodup (encA := encNat) (encIn := encCQ) (list := CQ.head) (by fun_prop)).comp
    Enc.inst_query
  have h2 := (decide_nodup (encA := encNat) (encIn := encCQ) (list := CQ.head) (by fun_prop)).comp
    Enc.inst_candidate
  have h3 := safeB_pt.comp Enc.inst_query
  have h4 := safeB_pt.comp Enc.inst_candidate
  have h5 : ComputableInPolyTime (fun x : Instance => x.candidate.head.length == x.query.head.length)
      enc encBool := by polytime
  have h6 : ComputableInPolyTime
      (fun x : Instance => (x.pos ++ x.neg).all (fun e => e.tuple.length == x.query.head.length))
      enc encBool := by polytime
  have h7 : ComputableInPolyTime (fun x : Instance =>
      arityB (x.query.body ++ x.candidate.body ++ (x.pos ++ x.neg).flatMap DataExample.facts))
      enc encBool := by unfold arityB; polytime
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' h3 h1) h4) h2) h5) h6) h7

end Up
