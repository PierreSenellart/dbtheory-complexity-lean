import Proof.CompWalk
import DescriptiveComplexity.PSpaceCompl

/-!
# Membership in PSPACE

The walk `wSpec` accepts exactly the structures that are not well-formed or
whose timed CEA fails to have synchronous resets: the complement of the
problem is SO(TC) definable, hence so is the problem (PSPACE is closed under
complement).
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

theorem accepts_iff {A : Type} [L.Structure A] [LinearOrder A] [Finite A] :
    ¬ (A ⊨ wfSentence ∧ problem A) ↔ wSpec.Accepts A := by
  haveI : Fintype A := Fintype.ofFinite A
  constructor
  · intro hn
    by_cases hwf : A ⊨ wfSentence
    · have h := wfP_iff.mp hwf
      have hp : ¬ problem A := fun hp => hn ⟨hwf, hp⟩
      rw [problem_iff_sync h] at hp
      exact comp_main hwf (bad_of_not_sync hp)
    · let ρ : wB.Assignment A := fun _ _ => False
      exact ⟨ρ, ρ, (wSpec_src ρ).mpr (Or.inl hwf), (wSpec_tgt ρ).mpr (Or.inl hwf),
        Relation.ReflTransGen.refl⟩
  · rintro hacc ⟨hwf, hp⟩
    have h := wfP_iff.mp hwf
    rw [problem_iff_sync h] at hp
    exact sound_main hacc hwf hp

theorem compl_sotc : SOTCDefinable (wellFormed ⊓ problem)ᶜ := by
  refine ⟨wSpec, fun A _ _ _ _ => ?_⟩
  show ¬ (wellFormed ⊓ problem) A ↔ _
  rw [DecisionProblem.min_holds]
  exact accepts_iff

/-- **Membership**: the problem is in PSPACE. -/
theorem mem_PSPACE : (wellFormed ⊓ problem) ∈ PSPACE := by
  have := compl_sotc.compl
  rw [DecisionProblem.compl_compl] at this
  exact this

end Proof
