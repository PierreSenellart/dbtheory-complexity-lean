import Proof.Interp

/-!
# The one-call reduction from #Cycle Cover
-/

namespace Proof

open FirstOrder Language Structure Spec DescriptiveComplexity

section Covers

variable {V : Type} [Finite V] (R : V → V → Prop)

/-- Cycle covers (as relations) are the injective maps along the arcs. -/
noncomputable def coverEquiv :
    {F : V → V → Prop // IsCycleCover R F} ≃ Covers R where
  toFun F := ⟨F.2.toFun, fun x x' h =>
      (F.2.2.1 (F.2.toFun x)).unique (F.2.rel_toFun x) (h ▸ F.2.rel_toFun x'),
    fun x => F.2.2.2 x _ (F.2.rel_toFun x)⟩
  invFun σ := ⟨fun x y => σ.1 x = y, by
    have hsurj := Finite.injective_iff_surjective.mp σ.2.1
    refine ⟨fun x => ⟨σ.1 x, rfl, fun _ h => h.symm⟩, fun y => ?_, fun x y h => h ▸ σ.2.2 x⟩
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, hx, fun x' hx' => σ.2.1 (hx'.trans hx.symm)⟩⟩
  left_inv F := by
    apply Subtype.ext
    funext x y
    apply propext
    constructor
    · intro h; exact h ▸ F.2.rel_toFun x
    · intro h; exact ((F.2.1 x).unique h (F.2.rel_toFun x)).symm
  right_inv σ := by
    apply Subtype.ext
    funext x
    have h := (show IsCycleCover R (fun x y => σ.1 x = y) from (by
      have hsurj := Finite.injective_iff_surjective.mp σ.2.1
      refine ⟨fun x => ⟨σ.1 x, rfl, fun _ h => h.symm⟩, fun y => ?_, fun x y h => h ▸ σ.2.2 x⟩
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨x, hx, fun x' hx' => σ.2.1 (hx'.trans hx.symm)⟩)).rel_toFun x
    exact h.symm

end Covers

section Count

variable (A : Type) [Language.digraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem count_interp :
    (Spec.problem.restrict Spec.wfSentence) (interp.MapRel A) =
      Nat.card A + SharpCycleCover A := by
  have hwf : interp.MapRel A ⊨ Spec.wfSentence := by
    rw [StrongHomClass.realize_sentence (equivE (A := A)), realize_wfSentence]
    exact wf
  rw [CountingProblem.restrict_of_realize _ _ _ hwf]
  change msCount (interp.MapRel A) = _
  rw [show msCount (interp.MapRel A) = msCount (E (arcA A)) from
    Spec.problem.iso_invariant (equivE (A := A)), msCount_E]
  congr 1
  change _ = Nat.card {F : A → A → Prop // IsCycleCover (fun x y : A => DGArc x y) F}
  exact (Nat.card_congr (coverEquiv _)).symm

end Count

/-- **The reduction**: `#CC = #ms − n`. -/
noncomputable def reduction : SharpCycleCover ≤ᶜ[≤] Spec.problem.restrict Spec.wfSentence where
  Tag := Tag
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨.lf, fun _ => a, by simp [interp, domF]⟩
  post := .sub .oracle (.poly .univ)
  correct := fun A _ _ _ _ => by
    change SharpCycleCover A = (Spec.problem.restrict Spec.wfSentence) (interp.MapRel A) -
      (PolyTerm.univ : PolyTerm Language.digraph).eval A
    rw [count_interp, PolyTerm.eval_univ]
    omega

end Proof
