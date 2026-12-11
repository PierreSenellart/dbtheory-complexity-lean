import Proof.GameSem

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Main

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

theorem wins_iff_gw [Nonempty A] (hwf : A ⊨ wfSentence) (ρ : spec.State A) :
    spec.Wins ρ ↔ GW (A := A) ρ := by
  constructor
  · intro h
    induction h with
    | won hw => exact GW.won ((spec_isWon _).mp hw).2
    | ex hu hm _ ih => exact GW.ex (fun h => hu ((spec_isUniv _).mpr h)) ((spec_move _ _).mp hm).2 ih
    | all hu hex _ ih =>
      refine GW.all ((spec_isUniv _).mp hu) ?_ fun σ hσ => ih σ ((spec_move _ _).mpr ⟨hwf, hσ⟩)
      obtain ⟨σ, hσ⟩ := hex
      exact ⟨σ, ((spec_move _ _).mp hσ).2⟩
  · intro h
    induction h with
    | won hw => exact SOGameSpec.Wins.won ((spec_isWon _).mpr ⟨hwf, hw⟩)
    | ex hu hm _ ih =>
      exact SOGameSpec.Wins.ex (fun h => hu ((spec_isUniv _).mp h)) ((spec_move _ _).mpr ⟨hwf, hm⟩) ih
    | all hu hex _ ih =>
      refine SOGameSpec.Wins.all ((spec_isUniv _).mpr hu) ?_ fun σ hσ =>
        ih σ ((spec_move _ _).mp hσ).2
      obtain ⟨σ, hσ⟩ := hex
      exact ⟨σ, (spec_move _ _).mpr ⟨hwf, hσ⟩⟩

theorem accepts_iff [Finite A] [Nonempty A] :
    (wellFormed ⊓ problem) A ↔ spec.Accepts A := by
  rw [DecisionProblem.min_holds]
  constructor
  · rintro ⟨hW, hP⟩
    have hwf : A ⊨ wfSentence := hW
    obtain ⟨j, ⟨e⟩⟩ := (wellFormed_iff A).mp hW
    have hY : IsYes j := by
      have := (problem.iso_invariant e).mp hP
      rwa [problem_word, parse_ser] at this
    obtain ⟨hB, k, hk⟩ := hY
    refine ⟨startPt e, (spec_isStart _).mpr ⟨hwf, startPt_node e hB⟩, ?_⟩
    exact (wins_iff_gw hwf (startPt e)).mpr (start_win e hB k hk)
  · rintro ⟨ρ, hs, hw⟩
    obtain ⟨hwf, hS⟩ := (spec_isStart _).mp hs
    obtain ⟨j, ⟨e⟩⟩ := (wellFormed_iff A).mp hwf
    rw [wins_iff_gw hwf] at hw
    have hsem := (gw_sound e hw).2.2 hS
    have hB : j.program.IsBooleanProgram := (boolProg_iff e hS.1.1 hS.1.2).mp hS.2.1
    refine ⟨hwf, (problem.iso_invariant e).mpr ?_⟩
    rw [problem_word, parse_ser]
    exact ⟨hB, hsem⟩

end Main

/-- **Membership**: the problem is in EXPTIME. -/
theorem mem_EXPTIME : (wellFormed ⊓ problem) ∈ EXPTIME :=
  SOGameDefinable.mem_EXPTIME ⟨spec, fun _ _ _ _ _ => accepts_iff⟩

end FCD
