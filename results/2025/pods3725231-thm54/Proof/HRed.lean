import Proof.HInterp
import Proof.HRun
import DescriptiveComplexity.Problems.Machine.SpaceHard
import DescriptiveComplexity.PSpaceCompl
import DescriptiveComplexity.RelComposition

/-!
# Hardness: the reduction and PSPACE-hardness

Machine acceptance in bounded space reduces to the complement of the problem;
as PSPACE is closed under complement, the problem is PSPACE-hard.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

/-- The relativized structure is the output structure. -/
noncomputable def hEquiv (A : Type) [Language.turing.Structure A] [LinearOrder A] :
    hI.MapRel A ≃[L] OU A where
  toFun x := ⟨x.1, (realize_fHDom x.1.2 x.1.1 id).mp x.2⟩
  invFun u := ⟨u.1, (realize_fHDom u.1.2 u.1.1 id).mpr u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' f := isEmptyElim f
  map_rel' R xs := (realize_relF R _).symm

/-- The output decides the machine. -/
theorem hard_correct (A : Type) [Language.turing.Structure A] [LinearOrder A] [Fintype A]
    [Nonempty A] : NTMAcceptSpace A ↔ ¬ (OU A ⊨ wfSentence ∧ problem (OU A)) := by
  have hw : OU A ⊨ wfSentence := wfP_iff.mpr (hO A)
  rw [problem_iff_sync (hO A)]
  constructor
  · rintro ⟨h1, h2⟩ ⟨-, hs⟩
    exact (not_sync_iff _).mpr (comp_hard h1 h2) hs
  · intro hn
    have hs : ¬ HasSynchronousResets (TA (OU A)) := fun hs => hn ⟨hw, hs⟩
    exact sound_hard ((not_sync_iff _).mp hs)

/-- **The reduction**: machine acceptance in bounded space reduces to the
complement of the problem. -/
noncomputable def hRed : NTMAcceptSpace ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem)ᶜ where
  Tag := HT
  dim := 5
  toRelInterpretation := hI
  dom_nonempty A _ _ _ _ := by
    haveI := Fintype.ofFinite A
    refine ⟨.idx .init, mt A, ?_⟩
    show (fHDom (.idx .init) id).Realize (mt A)
    rw [realize_fHDom]
    exact allMin_amin
  correct A _ _ _ _ := by
    haveI := Fintype.ofFinite A
    rw [hard_correct A]
    show _ ↔ ¬ (wellFormed ⊓ problem) (hI.MapRel A)
    rw [(wellFormed ⊓ problem).iso_invariant (hEquiv A), DecisionProblem.min_holds]
    rfl

/-- Complements of relativized ordered reductions. -/
noncomputable def relCompl {L₁ L₂ : FirstOrder.Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    {P : DecisionProblem L₁} {Q : DecisionProblem L₂} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ where
  Tag := f.Tag
  tagFinite := f.tagFinite
  dim := f.dim
  toRelInterpretation := f.toRelInterpretation
  dom_nonempty := f.dom_nonempty
  correct A _ _ _ _ := not_congr (f.correct A)

/-- **Hardness**. -/
theorem hard_PSPACE : PSPACE.Hard (wellFormed ⊓ problem) := by
  apply PSPACE_hard_of_sotcDefinable
  intro L'' _ Q hQ
  have hQc : SOTCDefinable Qᶜ := hQ.compl
  have hN : Nonempty (Qᶜ ≤ʳᶠᵒ[≤] NTMAcceptSpace) :=
    (cofinalHard_iff _ NTMAcceptSpace).mp ntmAcceptSpace_PSPACE_complete.hard Qᶜ hQc
  obtain ⟨g⟩ := hN
  have f := relCompl (g.trans hRed)
  rw [DecisionProblem.compl_compl, DecisionProblem.compl_compl] at f
  exact ⟨f⟩

end Proof
