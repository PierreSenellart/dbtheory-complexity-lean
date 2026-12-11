import Spec
import Proof.Correct

/-!
# Corollary 5.2, first item

For every value of the fixed part, a first-order reduction (relativized, over ordered inputs)
from the L-complete problem REACHd to the well-formed yes-instances of APPROX(q, Σ, ε).

The paper derives the result from Proposition 5.1 and the L-hardness of the complement of
CERTAINTY(q) for cyclic attack graphs (Koutris–Wijsen). Here both are proved:

* `Problem.Query.exists_two_cycle`: a cyclic attack graph has two atoms attacking each other;
* `Gadget`: the reduction from REACHd to the falsifiability of `R(x; y) ∧ S(y; x)`;
* `Problem.TwoCycle.lift_choice`, `Problem.TwoCycle.lift_mutual`: its lifting to `q`;
* `Problem.solver_eq_zero_iff`: Proposition 5.1 (every annotation is at least `N > ε`);
* `Proof.interp`, `Proof.correct`: the first-order interpretation writing the database in the
  encoding of `Spec`.
-/

open FirstOrder Language DescriptiveComplexity

namespace Proof

/-- The reduction from REACHd, for a given pair of atoms attacking each other. -/
noncomputable def reduction (P : Problem.Param) (tc : Problem.TwoCycle P.q) :
    REACHd ≤ʳᶠᵒ[≤] (Spec.wellFormed P ⊓ Spec.problem P) where
  Tag := Tag P (⌈P.ε⌉₊ + 1)
  dim := 2
  toRelInterpretation := interp P tc (⌈P.ε⌉₊ + 1)
  dom_nonempty := fun A _ _ _ _ =>
    ⟨.node .vtx, fun _ => Classical.arbitrary A, by
      rw [dom_eq]; exact dom_pos (t := OTag.node Kind.vtx) rfl _⟩
  correct := fun A _ _ _ _ => correct (by
    have := Nat.le_ceil P.ε
    push_cast
    linarith)

end Proof

theorem main : MainStatement := by
  intro P
  obtain ⟨F, G, hFG, hGF⟩ := Problem.Query.exists_two_cycle P.cyclic
  exact LOGSPACE.hard_of_relOrderedReduction (Proof.reduction P ⟨F, G, hFG, hGF⟩)
    reachd_LOGSPACE_hard
