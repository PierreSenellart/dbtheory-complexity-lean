import Proof.Main

/-!
# The reduction from any co-RE problem, and Proposition 18.3 (safety)
-/

namespace Proof

open FirstOrder FirstOrder.Language DescriptiveComplexity Problem

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational]

theorem toks_ne_nil {B : SOBlock} (φ : (Lst L B).Sentence) (A : Type) [L.Structure A] [LinearOrder A]
    [Fintype A] : Spec.toks (instA φ A) ≠ [] := by
  simp [Spec.toks, Spec.listToks, instA, schemaA]

/-- **The reduction**: a co-RE problem `Q`, whose complement is defined by the `∃SO[new]`
kernel `φ`, reduces to RA safety. -/
noncomputable def red (Q : DecisionProblem L) (B : SOBlock) (φ : (Lst L B).Sentence)
    (hφ : ∀ (A : Type) [L.Structure A] [Finite A] [Nonempty A],
      Qᶜ A ↔ ∃ m : ℕ, SORealize (newLang L) (A ⊕ Fin m) [B] φ true) :
    Q ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tag (specA (L := L) φ)
  dim := dimOf (specA (L := L) φ)
  toRelInterpretation := interp (specA φ)
  dom_nonempty := by
    intro A _ _ _ _
    letI := Fintype.ofFinite A
    have hlen : (specW (specA φ) (A := A) 0 (specA φ)).length = (Spec.toks (instA φ A)).length := by
      rw [length_specW, toks_instA]
    have hne : specW (specA φ) (A := A) 0 (specA φ) ≠ [] := by
      intro h
      rw [h, List.length_nil] at hlen
      exact toks_ne_nil φ A (List.eq_nil_of_length_eq_zero hlen.symm)
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨w.1, w.2, (realize_DomF w).mpr (domP_specW 0 _ rfl w hw)⟩
  correct := by
    intro A _ _ _ _
    letI := Fintype.ofFinite A
    obtain ⟨e⟩ := iso_encoding (specA φ) (instA φ A) (toks_instA φ A).symm (close_ok φ A)
    rw [(Spec.wellFormed ⊓ Spec.problem).iso_invariant e]
    have hf := Spec.faithful (instA φ A)
    change Problem.IsYes (instA φ A) ↔
      (Spec.wellFormed ⊓ Spec.problem) (Fin (Spec.toks (instA φ A)).length) at hf
    rw [← hf, isYes_instA_iff, ← hφ A]
    exact ⟨fun h hc => hc h, fun h => Classical.not_not.mp h⟩

end Proof

open DescriptiveComplexity in
theorem main_proof : MainStatement := by
  unfold MainStatement
  show CofinalHard _ _
  refine (cofinalHard_iff _ _).mpr fun Q hQ => ?_
  have hQ' : SigmaSONewDefinable Qᶜ := hQ
  obtain ⟨B, φ, hφ⟩ := hQ'
  exact ⟨Proof.red Q B φ hφ⟩
