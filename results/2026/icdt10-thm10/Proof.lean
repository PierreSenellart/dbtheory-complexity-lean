import Spec
import Proof.Membership
import Proof.WF
import DescriptiveComplexity.Problems.ThreeColorability

/-!
# Theorem 10: Schedulability is NP-complete

* Membership (`Spec.wf_problem_mem_NP`, in `Proof.Membership`): a schedule and a serial
  schedule are guessed as relations (Theorem 10's "the schedule serves as witness").
* Hardness: an ordered first-order reduction from 3-colorability, which is NP-hard in the
  library. 3-colorability is 2-Orientability (Proposition 11, by Gallai–Roy–Vitaver; the
  argument is inlined in `SchedProof.coloring_of_core_holds`), and the reduction is the one
  of Proposition 12 (with the bound fixed to the transaction length plus 2, see
  `Proof.Core`). Its images are well-formed (`SchedProof.wf_map`).
-/

open DescriptiveComplexity Spec SchedProof

/-- The ordered first-order reduction from 3-colorability to Schedulability. -/
noncomputable def threeCol_ordered_fo_reduction_sched : ThreeCol ≤ᶠᵒ[≤] problem where
  Tag := RTag
  dim := 3
  toInterpretation := schedInterp
  correct _ _ _ _ _ := holds_map_iff.symm

/-- The same reduction, into well-formed structures. -/
noncomputable def threeCol_ordered_fo_reduction_wf_sched :
    ThreeCol ≤ᶠᵒ[≤] (wellFormed ⊓ problem) :=
  threeCol_ordered_fo_reduction_sched.withInvariant wellFormed
    (fun _ _ _ _ _ => (wellFormed_iff _).2 wf_map)

theorem main : MainStatement :=
  ⟨wf_problem_mem_NP,
    NP.hard_of_orderedReduction threeCol_ordered_fo_reduction_wf_sched threeCol_NP_hard⟩
