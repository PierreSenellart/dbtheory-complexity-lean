import Spec
import Proof.Red

/-!
# Corollary 6.4 (2): minimization of forest-shaped (U)CRPQs is PSPACE-hard

Every SO(TC)-definable (PSPACE) problem `Q` has a complement in PSPACE (`PSPACE = coPSPACE`),
which reduces to SUCCINCT-REACH; complementing that reduction gives `Q ≤ SUCCINCT-REACHᶜ`, and
`Inst.red` reduces SUCCINCT-REACHᶜ to the minimization problem (for CRPQs and for UCRPQs),
through containment of regular expressions and the two-atom gadget of Theorem 6.2.
-/

open DescriptiveComplexity FirstOrder Language

theorem main : MainStatement := by
  intro q
  refine PSPACE_hard_of_sotcDefinable _ fun Q hQ => ?_
  obtain ⟨g⟩ := succinctReach_hard_of_sotcDefinable Qᶜ hQ.compl
  have g' : Q ≤ᶠᵒ[≤] SUCCINCTREACHᶜ := by
    have := g.compl
    rwa [DecisionProblem.compl_compl] at this
  exact ⟨g'.toRel.trans (Inst.red q)⟩
