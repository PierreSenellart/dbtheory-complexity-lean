import Spec
import Proof.Interp

/-!
# Theorem 3.13: D-3GMOP is NP-hard

The proof follows the reduction of Lemmas 3.15 and 3.16 of the paper, from 3SAT, composed into
one first-order reduction and adapted so that it is first-order definable (see
`Proof.Clean` for the graph and `Proof.Interp` for the interpretation):

* the copies of every variable are chained into a cycle of implications, as in the proof of
  Lemma 3.15, so that every node has degree at most `3` already for 3SAT inputs;
* the threshold is the constant `q = 2/3` instead of `(n + 2m)/(n + 3m)` (which a first-order
  interpretation cannot write in binary), after balancing the gadgets so that the number of
  special nodes is twice the number of heavy edges.

The counting argument of Claim 3.17, the extraction of an assignment of Claim 3.18 and the
fan-shaped partition of Claim 3.19 are `GM.heavy_subset_of_ge`, `GM.backward` and
`GM.forward`.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace GM

/-- **3SAT reduces to D-3GMOP** by a relativized ordered first-order reduction. -/
noncomputable def threeSat_reduction : ThreeSAT ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := OT
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ =>
    ⟨.p0, fun _ => mn, by simp [interp, domF, mn_le]⟩
  correct := fun A _ _ _ _ => by
    have : Fintype A := Fintype.ofFinite A
    rw [DecisionProblem.min_holds]
    change ThreeSatisfiable A ↔ (interp.MapRel A ⊨ wfSentence) ∧ Holds (interp.MapRel A)
    rw [realize_wfSentence, holds_iff, ← threeSat_iff_gYes]
    exact ⟨fun h => ⟨wf, h⟩, fun h => h.2⟩

end GM

theorem main : MainStatement :=
  NP.hard_of_relOrderedReduction GM.threeSat_reduction threeSat_NP_hard
