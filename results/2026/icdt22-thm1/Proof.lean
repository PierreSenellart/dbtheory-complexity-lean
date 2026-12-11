import Spec
import Proof.Final
import DescriptiveComplexity.PSpaceCompl
import DescriptiveComplexity.Problems.SuccinctReach

/-!
# Proof of Theorem 1

Determinacy for regular path queries and views is PSPACE-hard under all-walks, trail and
shortest walk semantics, even for deterministic automata.

The paper reduces from the emptiness of the intersection of deterministic automata (in its
"union universality" form): with two fresh symbols `start`, `end`, the query accepts
`start · Σ* · end` and the view automata accept `start · L(Aᵢ) · end`; the view determines
the query iff `L(A₁) ∪ … ∪ L(Aₙ) = Σ*` (`Thm1.determines_iff`, the paper's argument done
directly on Definition 13).

The library has no automata problem, so the union-universality instance is built here, as a
first-order interpretation, from the complement of SUCCINCT-REACH (PSPACE-hard since
PSPACE = coPSPACE): the words are sequences of blocks (one Boolean valuation of the universe
each, in the order of the universe), and the view automata check, deterministically, the
format of the blocks (`Proof.Format`), each clause of each group (`Proof.Checks`), and the
links between consecutive blocks (`Proof.Checks`). A word escapes all of them iff it
describes a path from a source state to a target state (`Thm1.core`, `Thm1.reach_iff`).
-/

open FirstOrder Language DescriptiveComplexity

namespace Thm1

/-- **The reduction**: the complement of SUCCINCT-REACH reduces to determinacy (on
well-formed instances with deterministic automata), for each semantics. -/
noncomputable def reduction (q : Problem.Param) :
    SUCCINCTREACHᶜ ≤ʳᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := Tag
  dim := 1
  toRelInterpretation := interp
  dom_nonempty A _ _ _ _ :=
    ⟨.inl (.sym 0 false), fun _ => Classical.arbitrary A, by
      simp [interp, tagDom, LTag.dom, domF]⟩
  correct A _ _ _ _ := by
    obtain ⟨m0, hm0⟩ := exists_minA (A := A)
    show ¬ SuccinctReachable A ↔ _
    rw [DecisionProblem.min_holds, Spec.wellFormed_iff]
    exact ⟨fun h => ⟨wf_BB hm0, (problem_BB_iff q).2 h⟩, fun h => (problem_BB_iff q).1 h.2⟩

/-- The complement of SUCCINCT-REACH is PSPACE-hard. -/
theorem succinctReach_compl_hard : PSPACE.Hard SUCCINCTREACHᶜ := by
  apply PSPACE_hard_of_sotcDefinable
  intro L'' _ Q hQ
  obtain ⟨f⟩ := succinctReach_hard_of_sotcDefinable Qᶜ hQ.compl
  have g := f.compl
  rw [DecisionProblem.compl_compl] at g
  exact ⟨g.toRel⟩

end Thm1

theorem main : MainStatement := fun q =>
  PSPACE.hard_of_relOrderedReduction (Thm1.reduction q) Thm1.succinctReach_compl_hard
