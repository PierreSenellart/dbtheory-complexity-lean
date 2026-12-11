import Proof.HardMain

/-!
# The reduction from CVP, and PTIME-hardness for every class `PT`
-/

namespace WhyMin.Hard
open Problem Spec DescriptiveComplexity FirstOrder Language Structure

theorem correct (c : Case) (A : Type) [Language.circuit.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : CVP A ↔ (wellFormed (qStar c) ⊓ problem (qStar c)) ((interp c).Map A) := by
  have := (interp c).map_finite A
  obtain ⟨ι, hι⟩ := exists_injective_nat (A := (interp c).Map A)
  let t : Fin (qStar c).answer.arity → (interp c).Map A := fun j => j.elim0
  have ht : RelMap (tupRel (qStar c)) t := by
    rw [FOInterpretation.relMap_map]
    show (⊤ : CL.Formula (Fin 0 × Fin 1)).Realize (M := A) _
    exact Formula.realize_top.mpr trivial
  obtain ⟨x, hx, hxt⟩ := exists_reads ι t ht
  have hwf : wellFormed (qStar c) ((interp c).Map A) := by
    rw [wellFormed_iff]
    refine ⟨?_, t, ht, fun t' _ => funext fun j => j.elim0⟩
    intro h
    exact h
  rw [inf_iff_of_reads hι hx hwf, isYes_iff]
  have he : Function.Injective (ι ∘ emb c) := hι.comp (Equiv.injective _)
  have hpart : ∀ k, (↑(partOf x k) : Set Fact) = Dst (ι ∘ emb c) := by
    intro k
    rw [hx.1 k]
    ext f
    exact mem_factsOf k f
  have hdb : (↑x.db : Set Fact) = Dst (ι ∘ emb c) := hpart .db
  have hsub : (↑x.sub : Set Fact) = Dst (ι ∘ emb c) := hpart .sub
  have htup : x.tuple = [] := by rw [hxt]; rfl
  show CircuitAccepts A ↔ _
  constructor
  · intro hacc
    refine ⟨databaseOver_of_reads hx .db, tuple_length_of_reads hx, by simp [htup],
      Finset.coe_subset.mp (by rw [hdb, hsub]), ?_, ?_⟩
    · rw [hsub, htup]
      exact goal_der hacc
    · intro α hα hd
      rw [hsub, htup] at hd
      have hαD : α ∈ Dst (ι ∘ emb c) := by rw [← hsub]; exact hα
      exact (cover Set.sdiff_subset he hd hαD).2 rfl
  · rintro ⟨-, -, -, -, hd, -⟩
    rw [hsub, htup] at hd
    exact goal_sound subset_rfl he hd

/-- The ordered first-order reduction from CVP to `WhyMinimal_PT[Q⋆]`. -/
noncomputable def cvpRed (c : Case) :
    CVP ≤ᶠᵒ[≤] (wellFormed (qStar c) ⊓ problem (qStar c)) where
  Tag := Unit
  dim := 1
  toInterpretation := interp c
  correct := fun A _ _ _ _ => correct c A

/-- **Hardness**: `WhyMinimal_PT[Q⋆]` is PTIME-hard, for every class `PT`. -/
theorem hard (c : Case) : PTIME.Hard (wellFormed (qStar c) ⊓ problem (qStar c)) :=
  PTIME.hard_of_orderedReduction (cvpRed c) cvp_PTIME_hard

end WhyMin.Hard
