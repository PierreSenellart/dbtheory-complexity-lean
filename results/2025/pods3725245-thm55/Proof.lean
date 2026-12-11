import Spec
import Proof.Interp

/-!
# Theorem 5.5: `RES_set(L)` is NP-hard for every four-legged language `L`

By a first-order reduction from Vertex Cover. From the four-legged hypothesis we get stable
legs (Lemma 5.5, `Proof.exists_legs`); each (ordered) edge of the input graph is replaced by
a gadget (`Proof.GE`), whose correctness is `Proof.gadget_correct`; the gadget database is
defined by a quantifier-free interpretation (`Proof.interp`).
-/

open FirstOrder Language DescriptiveComplexity Proof

/-- Stable legs for the language of `q`. -/
noncomputable def legsOf (q : Problem.Param) : Legs q.lang :=
  Classical.choice (exists_legs q.fourLegged)

/-- The reduction from Vertex Cover to `RES_set(L)`. -/
noncomputable def vertexCover_fo_reduction_res (q : Problem.Param) :
    VertexCover ≤ᶠᵒ (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := Tag (Mx (legsOf q))
  tagNonempty := ⟨.tl 0⟩
  dim := 2
  toInterpretation := interp q (legsOf q)
  correct := fun A _ _ _ => by
    classical
    have := Fintype.ofFinite A
    set lg := legsOf q
    have hE : (Spec.Edge q (A := (interp q lg).Map A)) = GE lg EdA := by
      funext x a y
      obtain ⟨t1, z1⟩ := x
      obtain ⟨t2, z2⟩ := y
      exact propext (interp_edge q lg t1 z1 a t2 z2)
    have hM : {x : (interp q lg).Map A | Spec.Marked q x} =
        {u : Nd lg A | GM lg EdA MGMarked u} := by
      ext ⟨t, z⟩
      exact interp_marked q lg t z
    have hwf : Spec.wellFormed q ((interp q lg).Map A) := by
      change (interp q lg).Map A ⊨ (⊤ : (Spec.L q).Sentence)
      simp [Sentence.Realize]
    have hcorr := gadget_correct lg q.fourLegged.1 (MGAdj (A := A)) (MGMarked (A := A))
    rw [DecisionProblem.min_holds]
    change Finite A ∧ CoverOn (MGAdj (A := A)) (MGMarked (A := A)) ↔
      _ ∧ Spec.Holds q ((interp q lg).Map A)
    unfold Spec.Holds
    rw [hE, hM]
    constructor
    · rintro ⟨-, hcov⟩
      exact ⟨hwf, FOInterpretation.map_finite _ _, interp_other q lg, hcorr.mp hcov⟩
    · rintro ⟨-, -, -, hres⟩
      exact ⟨inferInstance, hcorr.mpr hres⟩

theorem main : MainStatement := fun q =>
  NP.hard_of_foReduction (vertexCover_fo_reduction_res q) vertexCover_NP_hard
