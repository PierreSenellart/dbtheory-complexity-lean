import Proof.Kernel

/-!
# MinNodeMaxFlow (on well-formed structures) is in NP
-/

namespace MFProof

open Spec DescriptiveComplexity FirstOrder Language Structure

/-- **Membership**: well-formed MinNodeMaxFlow is `Σ₁`-definable. -/
theorem sigmaSODefinable : SigmaSODefinable 1 (Spec.wellFormed ⊓ Spec.problem) := by
  refine ⟨[mfBlock], rfl, (LHom.sumInl.onSentence wfSentence) ⊓ certKernel, ?_⟩
  intro A _ _ _
  have hreal : ∀ ρ : mfBlock.Assignment A,
      (@Sentence.Realize KL A (@sumStructure _ _ A _ (mfBlock.structure ρ))
        ((LHom.sumInl.onSentence wfSentence) ⊓ certKernel)) ↔
        (WF A ∧ @KCert A (@sumStructure _ _ A _ (mfBlock.structure ρ))) := by
    intro ρ
    letI := mfBlock.structure ρ
    rw [Sentence.realize_inf, LHom.sumInl.realize_onSentence (M := A) wfSentence,
      realize_wfSentence]
    refine and_congr_right fun hW => ?_
    exact realize_certKernel (M := A) hW.1
  refine Iff.trans (?_ : _ ↔ ∃ ρ : mfBlock.Assignment A,
    (WF A ∧ @KCert A (@sumStructure _ _ A _ (mfBlock.structure ρ))))
    (exists_congr fun ρ => (hreal ρ).symm)
  show (wellFormed A ∧ Holds A) ↔ _
  constructor
  · rintro ⟨hwf, -, hY⟩
    have hW : WF A := wellFormed_iff.mp hwf
    obtain ⟨Fl, PS, CY, Cut, Inj, hC⟩ := cert_of_yes hW hY
    let ρ : mfBlock.Assignment A := fun i => match i with
      | .fl => fun w : Fin 3 → A => Fl (w 0) (w 1) (w 2)
      | .ps b => fun w : Fin 4 → A => PS b (w 0) (w 1) (w 2) (w 3)
      | .cy b => fun w : Fin 4 → A => CY b (w 0) (w 1) (w 2) (w 3)
      | .cut => fun w : Fin 1 → A => Cut (w 0)
      | .inj => fun w : Fin 2 → A => Inj (w 0) (w 1)
    refine ⟨ρ, hW, ?_⟩
    letI := mfBlock.structure ρ
    exact ⟨hC.chain, hC.cons, hC.cap, hC.cut_src, hC.cut_snk, hC.cut_out, hC.cut_in,
      hC.inj_ex, hC.inj_inj⟩
  · rintro ⟨ρ, hW, hK⟩
    letI := mfBlock.structure ρ
    have hC : Cert (A := A) (fun e x p => KFl e x p) (fun b v e x p => KPS b v e x p)
        (fun b v e x p => KCY b v e x p) (fun x => KCut x) (fun v w => KInj v w) :=
      ⟨hK.chain, hK.cons, hK.cap, hK.cut_src, hK.cut_snk, hK.cut_out, hK.cut_in, hK.inj_ex,
        hK.inj_inj⟩
    exact ⟨wellFormed_iff.mpr hW, ‹Finite A›, yes_of_cert hW hC⟩

theorem mem_NP : (Spec.wellFormed ⊓ Spec.problem) ∈ NP := sigmaSODefinable

end MFProof
