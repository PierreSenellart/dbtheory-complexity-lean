import Proof.HardPolyTime
import Spec
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Hardness
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Completeness

/-!
# `Πᵖ₂`-hardness
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

theorem hardness : PiPHard 2 Spec.enc {i | IsYes i} := by
  intro α enc A hA
  obtain ⟨f, hf, hspec⟩ := QuantifiedSAT.exists_tableauReduction (by norm_num : 1 ≤ 2)
    (compl_mem_SigmaP_of_mem_PiP hA)
  let g (a : α) : PrenexQBF := ⟨(f a).blocks, (f a).matrix.not⟩
  have hg : ComputableInPolyTime g enc encPrenexQBF := by
    unfold g
    have hn := TQBF.computableInPolyTime_not (encPrenexQBF_matrix_polyTime hf)
    fun_prop
  have hwell (a : α) : (g a).WellFormed 2 :=
    ⟨(hspec a).1.1, QBF.quantifierFree_not.mpr (hspec a).1.2.1, (hspec a).1.2.2⟩
  refine ⟨fun a => red' (g a), red'_pt.comp hg, fun a => ?_⟩
  simp only [Set.mem_setOf_eq]
  rw [red'_eq (hwell a).2.1, red_correct (hwell a), ← truth_iff (hwell a)]
  have hd := QBF.eval_blocks_dual true (f a).blocks (f a).matrix (fun _ => false)
  change ((g a).formula false).eval (fun _ => false) =
    !((f a).formula true).eval (fun _ => false) at hd
  rw [hd]
  have heq := (hspec a).2.2
  simpa only [Set.mem_compl_iff, Bool.not_eq_true', ← Bool.not_eq_true, not_not] using
    not_congr heq

end Hard
