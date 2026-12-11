import Proof.HardCorrect

/-!
# NP-hardness under the core promise

Every problem agreeing with `Spec.problem` on the well-formed structures satisfying the
promise is NP-hard: Clique reduces to it by the ordered first-order reduction of
`Proof.HardInterp`, whose images are well formed, satisfy the promise, and are
yes-instances exactly when the marked graph is a yes-instance of Clique.
-/

namespace Proof.Hard

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

/-- The ordered reduction from Clique to any problem agreeing with `Spec.problem` under
the promise. -/
noncomputable def reduction (P' : DecisionProblem L)
    (hP : wellFormed ⊓ promise ⊓ P' = wellFormed ⊓ promise ⊓ problem) : Clique ≤ᶠᵒ[≤] P' where
  Tag := HT
  dim := 2
  toInterpretation := interp
  correct := fun A _ _ _ _ => by
    let := Fintype.ofFinite A
    obtain ⟨m, hm⟩ : ∃ m : A, ∀ a : A, m ≤ a := by
      obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
      exact ⟨m, hm⟩
    let nm : A → ℕ := fun a => (Fintype.equivFin A a : ℕ)
    have hnm : Function.Injective nm :=
      Fin.val_injective.comp (Fintype.equivFin A).injective
    have : Finite (interp.Map A) := interp.map_finite A
    have hr : Reads (interp.Map A) (inst A nm) := ⟨_, readsWith_map hm hnm⟩
    have hw : wellFormed (interp.Map A) := (realize_wfSentence (A := interp.Map A)).mpr
      (clean_map hm)
    have hpr : promise (interp.Map A) := ⟨_, hr, promise_inst nm hnm⟩
    have hprob : problem (interp.Map A) ↔ IsYes (inst A nm) :=
      ⟨fun ⟨j, hj, hy⟩ => ((hr.iff hj).1).mpr hy, fun h => ⟨_, hr, h⟩⟩
    have hPe := congrArg (fun P : DecisionProblem L => P.Holds (interp.Map A)) hP

    have hP' : P' (interp.Map A) ↔ problem (interp.Map A) := by
      have h1 : (wellFormed ⊓ promise ⊓ P') (interp.Map A) ↔ P' (interp.Map A) := by
        simp only [DecisionProblem.min_holds]; exact ⟨fun h => h.2, fun h => ⟨⟨hw, hpr⟩, h⟩⟩
      have h2 : (wellFormed ⊓ promise ⊓ problem) (interp.Map A) ↔ problem (interp.Map A) := by
        simp only [DecisionProblem.min_holds]; exact ⟨fun h => h.2, fun h => ⟨⟨hw, hpr⟩, h⟩⟩
      rw [← h1, ← h2]
      exact Iff.of_eq hPe
    rw [hP', hprob, isYes_inst_iff_clique nm hnm]

/-- Every problem agreeing with `Spec.problem` under the promise is NP-hard. -/
theorem hard (P' : DecisionProblem L)
    (hP : wellFormed ⊓ promise ⊓ P' = wellFormed ⊓ promise ⊓ problem) : NP.Hard P' :=
  NP.hard_of_orderedReduction (reduction P' hP) clique_NP_hard

end Proof.Hard
