import Proof.Mem.KerC

/-!
# Membership in `Σᵖ₃`

The second-order sentence `∃ B1 ∀ B2 ∃ B3. kerF`, with the merged kernel `kerF`, defines the
problem on the well-formed structures.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Mem

open FirstOrder Language Structure DescriptiveComplexity Spec

noncomputable def kerS : Lk.Sentence := kerF (β := Empty)

noncomputable def phiS : (soLang Spec.L Bs).Sentence := (unmergeHom Bs Spec.L).onSentence kerS

theorem altAssign_Bs {A : Type} (P : (mergeBlocks Bs).Assignment A → Prop) :
    altAssign A Bs P true ↔ ∃ ρ1, ∀ ρ2, ∃ ρ3, P (asg ρ1 ρ2 ρ3) := Iff.rfl

theorem real_asg (x : Problem.Instance) (ρ1 : B1.Assignment (encoding.Univ x))
    (ρ2 : B2.Assignment (encoding.Univ x)) (ρ3 : B3.Assignment (encoding.Univ x)) :
    @Sentence.Realize Lk (encoding.Univ x) (strK (asg ρ1 ρ2 ρ3)) kerS ↔
      CertOK x (certA ρ1) ∧ (Ic x (certA ρ1)).PsiFO (hqx x) (hcx x) (r1A ρ1) (r2A ρ2) (r3A ρ3) := by
  let _ := strK (A := encoding.Univ x) (asg ρ1 ρ2 ρ3)
  exact realize_kerF (x := x) (fun _ _ => Iff.rfl) (default : Empty → encoding.Univ x)

theorem kernel_iff (x : Problem.Instance) :
    (∃ ρ1 : B1.Assignment (encoding.Univ x), ∀ ρ2 : B2.Assignment (encoding.Univ x),
      ∃ ρ3 : B3.Assignment (encoding.Univ x),
        CertOK x (certA ρ1) ∧ (Ic x (certA ρ1)).PsiFO (hqx x) (hcx x) (r1A ρ1) (r2A ρ2) (r3A ρ3)) ↔
      Problem.IsYes x := by
  rw [isYes_iff_pos]
  constructor
  · rintro ⟨ρ1, h⟩
    obtain ⟨-, hC, -⟩ := h fun _ _ => False
    refine ⟨r1A ρ1, fun r2 => ?_⟩
    obtain ⟨ρ3, -, hp⟩ := h (enc2 r2)
    rw [ic_eq hC] at hp
    exact ⟨r3A ρ3, hp⟩
  · rintro ⟨r1, h⟩
    refine ⟨enc1 r1 (certx x), fun ρ2 => ?_⟩
    obtain ⟨r3, hr⟩ := h (r2A ρ2)
    refine ⟨enc3 r3, ?_⟩
    show CertOK x (certx x) ∧ (Ic x (certx x)).PsiFO (hqx x) (hcx x) r1 (r2A ρ2) r3
    rw [ic_eq (certOK_certx x)]
    exact ⟨certOK_certx x, hr⟩

/-- **The sentence defines the problem on encodings.** -/
theorem sorealize_enc (x : Problem.Instance) :
    SORealize Spec.L (encoding.Univ x) Bs phiS true ↔ Problem.IsYes x := by
  rw [phiS, sorealize_unmerge, altAssign_Bs, ← kernel_iff]
  exact exists_congr fun ρ1 => forall_congr' fun ρ2 => exists_congr fun ρ3 => real_asg x ρ1 ρ2 ρ3

theorem sorealize_empty (A : Type) [Spec.L.Structure A] [IsEmpty A] :
    ¬ SORealize Spec.L A Bs phiS true := by
  rw [phiS, sorealize_unmerge, altAssign_Bs]
  rintro ⟨ρ1, h⟩
  obtain ⟨ρ3, h⟩ := h fun _ _ => False
  let _ := strK (A := A) (asg ρ1 (fun _ _ => False) ρ3)
  change (kerF (β := Empty)).Realize default at h
  simp only [kerF, Formula.realize_iExs, Fin.exists_fin_succ_pi] at h
  obtain ⟨a, -⟩ := h
  exact isEmptyElim a

/-- The problem defined by the sentence. -/
noncomputable def Pk : DecisionProblem Spec.L where
  Holds A _ := SORealize Spec.L A Bs phiS true
  iso_invariant e := sorealize_iso e Bs phiS true

theorem pk_sigma : SigmaSODefinable 3 Pk := ⟨Bs, rfl, phiS, fun _ _ _ _ => Iff.rfl⟩

theorem pk_iff (A : Type) [Spec.L.Structure A] [Finite A] (hW : wellFormed A) :
    Pk A ↔ problem A := by
  rcases isEmpty_or_nonempty A with hA | hA
  · refine iff_of_false (sorealize_empty A) ?_
    rintro ⟨x, -, ⟨e⟩⟩
    exact isEmptyElim (e (⟨0, len_pos x⟩ : Fin (serialize x).length))
  · have : Fintype A := Fintype.ofFinite A
    let S := FinPresentation.ofStructure (L := Spec.L) A
    have g : A ≃[Spec.L] Fin S.card := FinPresentation.equivOfStructure A
    have hW' : wellFormed (Fin S.card) := (wellFormed.iso_invariant g).mp hW
    have hpos : 0 < S.card := Fintype.card_pos
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (decode_total S hpos hW')
    have hc : check S x = true := by
      unfold decode at hx
      split at hx
      · split at hx
        · next hc =>
          rw [Option.some.injEq] at hx
          subst hx
          exact hc
        · simp at hx
      · simp at hx
    obtain ⟨e2⟩ := iso_of_check S x hc
    let e : A ≃[Spec.L] encoding.Univ x := e2.comp g
    rw [problem_iff_of_iso x A e.symm]
    exact (Pk.iso_invariant e).trans (sorealize_enc x)

/-- **Membership**: the problem, on well-formed structures, is in `Σᵖ₃`. -/
theorem membership : (wellFormed ⊓ problem) ∈ SigmaP 3 := by
  have h := pk_sigma.inf_ofSentence wfSentence
  have h' : SigmaSODefinable 3 (wellFormed ⊓ problem) := by
    refine (sigmaSODefinable_congr ?_ 3).mp h
    intro A _ _
    simp only [DecisionProblem.min_holds]
    constructor
    · rintro ⟨hW, hP⟩; exact ⟨hW, (pk_iff A hW).mp hP⟩
    · rintro ⟨hW, hP⟩; exact ⟨hW, (pk_iff A hW).mpr hP⟩
  exact h'

end Mem
