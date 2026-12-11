import Proof.Interp

/-!
# Proposition 7.8 (second language): `RES_set(abcd|bef)` is NP-hard

Following the paper (Proposition 7.12 of the full version, through
Proposition 4.11), we reduce from Vertex Cover: every directed edge of the
input graph (loops ignored) is replaced by a copy of the gadget of Fig. 16,
glued at the in- and out-elements `t u`, `t v`, each node `u` carrying the
endpoint fact `s u -a-> t u`. The gadget's hypergraph of matches condenses to
an odd path of length 5, so a vertex cover of size `k` exists iff the
resilience is at most `k + 2 |E|` (`Proof.cover_iff_res`, proved by direct
counting in `Proof.Gadget`). The reduction is a tagged two-dimensional
quantifier-free first-order interpretation (`Proof.interp`).
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-- The combinatorial core: a vertex cover of `Adj` (loops ignored) at most as
large as the marked set exists iff the glued database has resilience at most
the number of marked elements plus twice the number of edges. -/
theorem cover_iff_res {A : Type} [Finite A] (Adj : A → A → Prop) (K : A → Prop)
    (E : A → A → Prop) (hE : ∀ u v, E u v ↔ u ≠ v ∧ Adj u v) :
    CoverOn Adj K ↔ Spec.ResAtMost (gfacts E) ({x | K x}.ncard + 2 * (edges E).ncard) := by
  constructor
  · rintro ⟨C, hcov, hcard⟩
    refine ⟨coverSet E {x | C x}, coverSet_subset _ _, ?_, coverSet_noWalk _ _ ?_⟩
    · have := coverSet_ncard E {x | C x}
      omega
    · intro u v he
      rw [hE] at he
      exact hcov u v he.1 he.2
  · rintro ⟨C, -, hcard, hw⟩
    obtain ⟨VC, hVC, hle⟩ := res_to_cover hw
    refine ⟨(· ∈ VC), fun x y hxy hadj => hVC x y ((hE x y).mpr ⟨hxy, hadj⟩), ?_⟩
    change VC.ncard ≤ _
    omega

/-- Correctness of the reduction. -/
theorem correct (A : Type) [Language.markedGraph.Structure A] [Finite A] :
    VertexCover A ↔ (Spec.wellFormed ⊓ Spec.problem) (interp.Map A) := by
  rw [DecisionProblem.min_holds]
  have hfin : Finite (interp.Map A) := interp.map_finite A
  change (Finite A ∧ CoverOn MGAdj MGMarked) ↔ Spec.wellFormed (interp.Map A) ∧
    (Finite (interp.Map A) ∧
      Spec.ResAtMost (Spec.facts (interp.Map A)) (Spec.budget (interp.Map A)).ncard)
  rw [budget_ncard, ← Spec.resAtMost_transfer phi phi_injective hF hR,
    ← cover_iff_res MGAdj MGMarked EE (fun _ _ => Iff.rfl)]
  simp only [Spec.wellFormed_holds, true_and]
  exact ⟨fun h => ⟨hfin, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩

/-- **Vertex Cover FO-reduces to `RES_set(abcd|bef)`.** -/
def vertexCover_fo_reduction_res : VertexCover ≤ᶠᵒ (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tag
  dim := 2
  toInterpretation := interp
  correct A _ _ _ := correct A

end Proof

/-- Proposition 7.8 (second language): `RES_set(abcd|bef)` is NP-hard. -/
theorem main : MainStatement :=
  NP.hard_of_foReduction Proof.vertexCover_fo_reduction_res vertexCover_NP_hard
