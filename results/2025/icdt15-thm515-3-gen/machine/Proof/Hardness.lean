import Proof.HardPoly
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Hardness

/-!
# `Π^p_2`-hardness of `⪯^edit-dist`-generalization-verification

Every `Π^p_2` problem reduces to the complement of the `∃∀`-quantified formulas (the library's
tableau reduction), which reduces to the verification problem by `Hard.red`.
-/

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity Problem

theorem hardness : PiPHard 2 Spec.enc {i | IsYes i} := by
  intro α enc A hA
  obtain ⟨f, hf, hspec⟩ :=
    QuantifiedSAT.exists_tableauReduction (i := 2) (by norm_num) (compl_mem_SigmaP_of_mem_PiP hA)
  refine ⟨fun x => Hard.red (f x), Hard.red_pt.comp hf, fun x => ?_⟩
  have h1 := (hspec x).2.2
  rw [Hard.formula_true_iff _ (hspec x).1] at h1
  change x ∈ A ↔ IsYes (Hard.red (f x))
  rw [Hard.isYes_red_iff _ (hspec x).1.2.1, ← h1]
  simp
