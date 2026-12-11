import Proof.Read

/-!
# The reduction from SAT-UNSAT
-/

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Spec

theorem treeHyp (A : Type) [Language.satPair.Structure A] [LinearOrder A] [Fintype A]
    [Nonempty A] : TreeHyp (rootE : E A) (toTree (inst A)) where
  read := read_root rootE rfl
  good := good_toTree _
  root := rfl
  reach := reach
  puniq := puniq
  ltsib := ltsib

theorem correct (A : Type) [Language.satPair.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : SATUNSAT A ↔ (wellFormed N2 ⊓ problem N2) (interp.MapRel A) := by
  have := Fintype.ofFinite A
  rw [(treeHyp A).holds_iff, ofTree_toTree, isYes_iff]

/-- The reduction from SAT-UNSAT. -/
noncomputable def reduction : SATUNSAT ≤ʳᶠᵒ[≤] (wellFormed N2 ⊓ problem N2) where
  Tag := Tg
  dim := 5
  toRelInterpretation := interp
  dom_nonempty A _ _ _ _ := by
    have := Fintype.ofFinite A
    exact ⟨.root, cm A, (dom_iff Tg.root (cm A)).mpr (allMin_cm (A := A))⟩
  correct A _ _ _ _ := correct A

end Red
