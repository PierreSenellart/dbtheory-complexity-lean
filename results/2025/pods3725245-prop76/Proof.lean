import Spec
import Proof.Count

/-!
# Proposition 7.6: `RES_set(ab|bc|ca)` is NP-hard

Following the paper (Proposition 7.6 via the gadget of Figure 13 and Proposition 4.11), we
reduce from Vertex Cover: each arc of the input graph is replaced by a copy of the gadget,
the endpoint facts `s_u →ᵃ t_u` being shared. The graph of matches is then the
7-subdivision of the input graph, so the resilience is at most `k + 3m` iff the graph has a
vertex cover of size at most `k` (Proposition 4.2). The reduction is a first-order
interpretation of dimension 2 with 11 tags (`Res.interp`).
-/

open FirstOrder FirstOrder.Language DescriptiveComplexity

namespace Res

/-- The first-order reduction from Vertex Cover to `RES_set(ab|bc|ca)` on well-formed
structures. -/
noncomputable def vertexCover_fo_reduction_res :
    VertexCover ≤ᶠᵒ (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tg
  dim := 2
  toInterpretation := interp
  correct A _ _ _ := by
    change (Finite A ∧ CoverOn (MGAdj (A := A)) (MGMarked (A := A))) ↔
      Spec.wellFormed (M A) ∧ Spec.ResHolds (M A)
    rw [correct]
    exact ⟨fun h => ⟨wellFormed_M, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩

end Res

theorem main : MainStatement :=
  NP.hard_of_foReduction Res.vertexCover_fo_reduction_res vertexCover_NP_hard
