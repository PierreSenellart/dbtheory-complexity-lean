import Proof.Interp

/-!
# NP-hardness of `k-Counterfactual Explanation({0,1}, D_H)` on well-formed structures
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

theorem odd_eq (q : Problem.Param) : q.1 = 2 * (q.1 / 2) + 1 := by
  obtain ⟨k, hk⟩ := q.2
  omega

/-- The reduction from Vertex Cover. -/
noncomputable def red (q : Problem.Param) : VertexCover ≤ᶠᵒ[≤] Spec.problem q where
  Tag := Tg (q.1 / 2)
  dim := 2
  toInterpretation := cfInterp (q.1 / 2)
  correct := fun A _ _ _ _ => by
    obtain ⟨m₀, hm⟩ : ∃ m : A, ∀ a, m ≤ a := Finite.exists_min id
    change HasSmallVertexCover A ↔ (relsOf ((cfInterp (q.1 / 2)).Map A)).Yes q.1
    rw [relsOf_map]
    have := yes_iff (p := q.1 / 2) (gAdj A) (gMk A) m₀ hm
    rw [← odd_eq q] at this
    exact ⟨fun h => this.mpr h.2, fun h => ⟨inferInstance, this.mp h⟩⟩

theorem wf_map (q : Problem.Param) (A : Type) [Language.markedGraph.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] : Spec.wellFormed q ((red q).toInterpretation.Map A) := by
  obtain ⟨m₀, hm⟩ : ∃ m : A, ∀ a, m ≤ a := Finite.exists_min id
  refine (realize_wfSentence q _).mpr ?_
  change (relsOf ((cfInterp (q.1 / 2)).Map A)).WF
  rw [relsOf_map]
  exact wf (gAdj A) (gMk A) m₀ hm

theorem hard (q : Problem.Param) : NP.Hard (Spec.wellFormed q ⊓ Spec.problem q) :=
  NP.hard_of_orderedReduction ((red q).withInvariant (Spec.wellFormed q)
    (fun A _ _ _ _ => wf_map q A)) vertexCover_NP_hard

end Proof
