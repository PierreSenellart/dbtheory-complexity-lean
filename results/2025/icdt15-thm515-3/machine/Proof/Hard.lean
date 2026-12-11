import Proof.HardPoly
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Completeness

/-!
# `⪯^edit-dist`-repair verification is `Π^p_2`-hard
-/

namespace Problem.Hard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- The reduction from quantified formulas with a universal first block. -/
noncomputable def redQBF (φ : QBF ℕ) : Instance :=
  if PrenexQBF.startsCorrectly false φ then red (PrenexQBF.parse false 2 φ) else noInst

theorem redQBF_polyTime : ComputableInPolyTime redQBF encQBF Spec.enc := by
  have h := ite (PrenexQBF.startsCorrectly_polyTime false)
    (red_polyTime.comp (PrenexQBF.parse_polyTime false 2))
    (const (encIn := encQBF) (encOut := Spec.enc) noInst)
  refine h.of_enc_eq fun φ => ?_
  simp only [redQBF, Function.comp_def]

theorem mem_PiSAT_iff_redQBF (φ : QBF ℕ) : φ ∈ PiSAT 2 ↔ IsYes (redQBF φ) := by
  unfold redQBF PiSAT
  by_cases h : PrenexQBF.startsCorrectly false φ = true
  · simp only [h, ite_true, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, true_and]
    exact mem_PiSAT_iff _
  · simp only [h, Bool.false_eq_true, ite_false, Set.mem_inter_iff, Set.mem_ofPred_eq, false_and,
      false_iff]
    exact not_isYes_noInst

theorem piPHard : PiPHard 2 Spec.enc {i | IsYes i} := by
  intro α enc A hA
  exact (PiSAT_piPHard (by norm_num) enc A hA).trans
    ⟨redQBF, redQBF_polyTime, fun φ => mem_PiSAT_iff_redQBF φ⟩

end Problem.Hard
