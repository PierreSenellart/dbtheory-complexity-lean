import Proof.Poly

/-! # Well-formedness is decidable in polynomial time -/

namespace Proof

open Problem Turing.MultiTapeTM ComputableInPolyTime Spec

/-- Consistent arities, as a Boolean test. -/
def consB (A : List Atom) : Bool :=
  A.all fun α => A.all fun β =>
    !(decide (α.rel = β.rel)) || decide (α.args.length = β.args.length)

/-- Safety, as a Boolean test. -/
def safeB (q : CQ) : Bool :=
  q.head.all fun v => q.body.any fun α => decide (v ∈ α.args)

/-- Well-formedness, as a Boolean test. -/
def wfB (x : Instance) : Bool :=
  consB (atomsOf x.q x.q') && safeB x.q && safeB x.q' &&
    decide (x.q.head.length = x.q'.head.length)

theorem wfB_iff (x : Instance) : wfB x = true ↔ WellFormed x.q x.q' := by
  simp [wfB, consB, safeB, WellFormed, ConsistentArities, CQ.Safe, CQ.arity, and_assoc,
    imp_iff_not_or]

theorem polyTime_consB : ComputableInPolyTime consB (encList encAtom) encBool := by
  unfold consB
  have hlen : ComputableInPolyTime (fun α : Atom => α.args.length) encAtom encUnary :=
    (length_list encNat).comp (encAtom_args_polyTime id')
  refine allWithInput id' (allWithInput (fst _ _) ?_)
  refine bool_or' (bool_not.comp (decide_eq' (encB := encNat) ?_ ?_)) (decide_eq' (encB := encUnary) ?_ ?_)
  · exact encAtom_rel_polyTime ((snd _ _).comp (fst _ _))
  · exact encAtom_rel_polyTime (snd _ _)
  · exact hlen.comp ((snd _ _).comp (fst _ _))
  · exact hlen.comp (snd _ _)

theorem polyTime_safeB : ComputableInPolyTime safeB encCQ encBool := by
  unfold safeB
  refine allWithInput (encCQ_head_polyTime id') (anyWithInput (encA := encAtom) ?_ ?_)
  · exact encCQ_body_polyTime (fst _ _)
  · exact decide_mem (encAtom_args_polyTime (snd _ _)) ((snd _ _).comp (fst _ _))

theorem polyTime_wfB : ComputableInPolyTime wfB Spec.enc encBool := by
  unfold wfB atomsOf
  have hq : ComputableInPolyTime (fun x : Instance => x.q) Spec.enc encCQ :=
    encInstance_q_polyTime id'
  have hq' : ComputableInPolyTime (fun x : Instance => x.q') Spec.enc encCQ :=
    encInstance_q'_polyTime id'
  refine bool_and' (bool_and' (bool_and' ?_ (polyTime_safeB.comp hq))
    (polyTime_safeB.comp hq')) ?_
  · exact polyTime_consB.comp (listAppend' (encCQ_body_polyTime hq) (encCQ_body_polyTime hq'))
  · exact decide_eq' (encB := encUnary) ((length_list encNat).comp (encCQ_head_polyTime hq))
      ((length_list encNat).comp (encCQ_head_polyTime hq'))

end Proof
