import Proof.Hard10

/-!
# Hardness: SUCCINCT-REACH reduces to the model checking problem
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

attribute [local instance low] Classical.propDecidable

section

variable (A : Type) [LT.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The least element. -/
noncomputable def m0 : A := (Finset.univ : Finset A).min' Finset.univ_nonempty

theorem m0_le (a : A) : m0 A ≤ a := Finset.min'_le _ _ (Finset.mem_univ a)

theorem cap_ok : (els A).length ≤ size (inst A) := by
  have h := headArgs_length_lt (I := inst A) (r := rule1 A) (by simp [inst, prog])
  simp [rule1] at h
  omega

theorem spells_inst :
    Spells ((Lay.interp LayR.layR).MapRel A) (serialize (inst A)) := by
  have h := Lay.spells_interp LayR.layR (m0 A) (m0_le A) LayR.scoped_layR
  rwa [LayR.run_layR (cap_ok A)] at h

theorem correct_inst :
    SUCCINCTREACH A ↔ (wellFormed ⊓ problem) ((Lay.interp LayR.layR).MapRel A) := by
  have hsp := spells_inst A
  rw [DecisionProblem.min_holds]
  change SuccinctReachable A ↔ _
  rw [← isYes_inst]
  constructor
  · intro hy
    refine ⟨(realize_wfSentence _).mpr (wellFormedWord_of_spells hsp (grammarOK_serialize _)),
      serialize (inst A), hsp, ?_⟩
    rw [parse_serialize, isYes_capArities]; exact hy
  · rintro ⟨-, l, hl, hy⟩
    rwa [hl.unique hsp, parse_serialize, isYes_capArities] at hy

end

/-- **The reduction.** -/
noncomputable def reduction : SUCCINCTREACH ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem) where
  Tag := Lay.Tg LayR.layR
  dim := 4
  toRelInterpretation := Lay.interp LayR.layR
  dom_nonempty := fun A _ _ _ _ => by
    letI : Fintype A := Fintype.ofFinite A
    obtain ⟨e, -, -, -⟩ := spells_inst A
    have hpos : 0 < (serialize (inst A)).length := by
      simp [serialize, topChunks, flatChunks, chunkOf]
    obtain ⟨⟨t, w⟩, h⟩ := e ⟨0, hpos⟩
    exact ⟨t, w, h⟩
  correct := fun A _ _ _ _ => by
    letI : Fintype A := Fintype.ofFinite A
    exact correct_inst A

/-- **Hardness.** -/
theorem hard : PSPACE.Hard (wellFormed ⊓ problem) :=
  PSPACE.hard_of_relOrderedReduction reduction succinctReach_PSPACE_hard

end FCD
