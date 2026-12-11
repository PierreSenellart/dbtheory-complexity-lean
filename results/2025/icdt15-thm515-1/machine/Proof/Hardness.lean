import Proof.RedPolyTime
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Completeness
import CslibFrontier.Computability.Complexity.Reduction.Guard

/-!
# `Σ₂`-hardness of edit-dist-bounded-fitting-existence
-/

namespace Hard

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Problem

theorem reducible : PolyTimeReducible encQBF Spec.enc (SigmaSAT 2) {i | IsYes i} := by
  refine PolyTimeReducible.of_guard (g := fun φ => PrenexQBF.startsCorrectly true φ &&
      decide ((PrenexQBF.parse true 2 φ).WellFormed 2))
    (f := fun φ => red (PrenexQBF.parse true 2 φ)) noInst ?_ ?_ noInst_not ?_
  · have h1 := PrenexQBF.startsCorrectly_polyTime true
    have h2 := (PrenexQBF.wellFormed_polyTime 2).comp (PrenexQBF.parse_polyTime true 2)
    exact bool_and' h1 h2
  · exact red_pt.comp (PrenexQBF.parse_polyTime true 2)
  · intro φ
    simp only [SigmaSAT, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Bool.and_eq_true,
      sigmaSAT_iff]
    tauto

theorem sigmaPHard : Cslib.Complexity.SigmaPHard 2 Spec.enc {i | IsYes i} :=
  (SigmaSAT_sigmaPHard (i := 2) (by norm_num)).trans reducible

end Hard
