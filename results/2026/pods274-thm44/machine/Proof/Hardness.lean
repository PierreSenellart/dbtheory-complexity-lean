import Proof.Bridge
import Proof.ReductionPoly

/-! # NP-hardness (the hardness part of Theorem 4.4) -/

open Cslib.Complexity

namespace Proof

theorem npHard (q : Problem.Param) : NPHard Spec.enc {i | Problem.IsYes q i} := by
  obtain ⟨W⟩ := nonempty_NH q.1 q.2
  refine Clique_npHard.trans ⟨reduce W, computableInPolyTime_reduce W, fun x => ?_⟩
  change x ∈ Clique ↔ Problem.IsYes q (reduce W x)
  rw [isYes_reduce_iff, coreYes_iff]

end Proof
