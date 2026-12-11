import Spec
import Proof.Final

/-!
# Theorem 5.7 (decision variant): proof

The diversity function, the ultrametric and the reduction from SAT are in `Proof/`:
* `Proof/Defs.lean`: the universe, the ultrametric `u` and the diversity function `δ`;
* `Proof/Ultra.lean`, `Proof/Mono.lean`: `u` is an ultrametric, `δ` a monotone diversity
  function extending it;
* `Proof/SigMax.lean`, `Proof/Reduction.lean`, `Proof/RedPoly.lean`: the reduction from SAT;
* `Proof/Compute.lean`, `Proof/ComputeCorrect.lean`, `Proof/Wrap.lean`, `Proof/Final.lean`:
  `δ` is computable in polynomial time by a Mathlib stack machine.
-/

open Cslib.Complexity

theorem main : MainStatement := by
  let q : Problem.Param :=
    ⟨Thm57.u, Thm57.δ, Thm57.u_ultrametric, Thm57.δ_diversity, Thm57.δ_mono,
      Thm57.δ_efficient⟩
  exact ⟨q, CookLevin.SAT_npHard.trans
    ⟨Thm57.red, Thm57.red_polyTime, fun φ => Thm57.red_correct φ⟩⟩
