import Proof.Interp

/-! # The reduction from directed Hamilton circuit -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Proof

open FirstOrder Language Structure Spec Problem DescriptiveComplexity Cell Dig Pin

theorem dom_nonempty' (c : Case) (A : Type) [Language.digraph.Structure A] [LinearOrder A]
    [Fintype A] [Nonempty A] :
    ∃ (t : Tag) (w : Fin 3 → A), ((interp c).domFormula t).Realize w := by
  refine ⟨((3 : Fin 15), (0 : Fin 8)), fun _ => bot A, ?_⟩
  change (domF c _).Realize _
  rw [realize_domF]
  simp [keyOf, G_mkKey, Gc, layout, layoutList, PinHolds, cellOut]

theorem correct' (c : Case) (A : Type) [Language.digraph.Structure A] [LinearOrder A]
    [Fintype A] [Nonempty A] :
    DirHamCircuit A ↔ (wellFormed (param c) ⊓ problem (param c)) ((interp c).MapRel A) := by
  let φ : (interp c).MapRel A ≃ {x : Key A // (G (arcR A) c x).isSome} :=
    Equiv.subtypeEquiv keyEquiv (fun p => realize_domF c p.1 p.2)
  obtain ⟨e⟩ := wordIso (Lk A) pairwise_Lk mem_Lk (G (arcR A) c) φ
    (fun a b => lt_mapRel c a b) (fun t a => sym_mapRel c t a)
  rw [(wellFormed (param c) ⊓ problem (param c)).iso_invariant e, DecisionProblem.min_holds]
  have hw : wellFormed (param c) (Fin (wordPres ((Lk A).filterMap (G (arcR A) c))).card) :=
    (realize_wordSentence _).mpr (wordLike_word _)
  rw [problem_word]
  change _ ↔ _ ∧ IsYes (param c) (decodeWord (param c) (W (arcR A) c))
  rw [decode_W, isYes_Iex]
  constructor
  · intro h
    exact ⟨hw, h.2⟩
  · intro h
    exact ⟨Finite.of_fintype A, h.2⟩

/-- The reduction, for each kind of volume assignment. -/
noncomputable def reduction (c : Case) :
    DirHamCircuit ≤ʳᶠᵒ[≤] (wellFormed (param c) ⊓ problem (param c)) where
  Tag := Tag
  dim := 3
  toRelInterpretation := interp c
  dom_nonempty := fun A _ _ _ _ => by
    have := Fintype.ofFinite A
    exact dom_nonempty' c A
  correct := fun A _ _ _ _ => by
    have := Fintype.ofFinite A
    exact correct' c A

end Proof
