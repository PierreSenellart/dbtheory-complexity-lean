import Proof.MemBuild

/-!
# Membership: the complement is in NEXPTIME
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Gen

open FirstOrder Language Structure DescriptiveComplexity Spec
open Classical

theorem mB_le (A : Type) [Spec.L.Structure A] [Fintype A] [Nonempty A] :
    mB A ≤ 2 ^ (2 * Nat.card (Fin 2 → A)) := by
  have hn : 1 ≤ Fintype.card A := Fintype.card_pos
  set n := Fintype.card A with hndef
  have hcard : Nat.card (Fin 2 → A) = n ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have hIx : Fintype.card (Ix A) ≤ n := Fintype.card_subtype_le _
  have hm : mB A = 2 * n ^ Fintype.card (Ix A) := by
    simp [mB, Fintype.card_sum, Fintype.card_fun, Vec, hndef]; ring
  rw [hm, hcard]
  have h1 : n ^ Fintype.card (Ix A) ≤ n ^ n := Nat.pow_le_pow_right hn hIx
  have h2 : n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
  have h3 : (2 ^ n) ^ n = 2 ^ (n ^ 2) := by rw [← pow_mul, sq]
  have h4 : 2 * 2 ^ (n ^ 2) ≤ 2 ^ (2 * n ^ 2) := by
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by norm_num)
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    omega
  calc 2 * n ^ Fintype.card (Ix A) ≤ 2 * 2 ^ (n ^ 2) := by
        have := h1.trans (h2.trans h3.le); omega
    _ ≤ _ := h4

section Main

variable {A : Type} [Spec.L.Structure A] [Fintype A] [Nonempty A]

theorem soRealize_iff (m : ℕ) :
    SORealize (newLang Language.cqGen) (A ⊕ Fin m) [memBlock] phiF true ↔
      ∃ ρ : memBlock.Assignment (A ⊕ Fin m),
        letI := memBlock.structure ρ
        (A ⊕ Fin m) ⊨ phiF := Iff.rfl

/-- The characterization of the complement by the sentence. -/
theorem compl_iff :
    ¬ (Spec.wellFormed A ∧ Spec.Holds A) ↔
      ∃ m ≤ 2 ^ (2 * Nat.card (Fin 2 → A)),
        SORealize (newLang Language.cqGen) (A ⊕ Fin m) [memBlock] phiF true := by
  let ρ0 : memBlock.Assignment (A ⊕ Fin 0) := fun _ _ => False
  constructor
  · intro hno
    by_cases hwf : Spec.wellFormed A
    · have hH : ¬ Spec.Holds A := fun h => hno ⟨hwf, h⟩
      have hw := wf_of_wellFormed hwf
      obtain ⟨q0, hq0, -⟩ := hw.qry_ex
      rw [holds_iff hw hq0] at hH
      by_cases hWF : WFs q0
      · by_cases hC : CondAs q0
        · have : ∃ e, SNegEx e ∧ ∃ h, PHs q0 e h := by
            by_contra hc
            push_neg at hc
            exact hH ⟨hWF, hC, fun e he ⟨h, hh⟩ => hc e he h hh⟩
          obtain ⟨e, he, h, hh⟩ := this
          refine ⟨mB A, mB_le A, (soRealize_iff _).mpr ⟨rhoB (imgB q0 h), ?_⟩⟩
          letI := memBlock.structure (rhoB (imgB q0 h))
          refine (realize_phiF _).mpr ?_
          refine Or.inr ⟨Sum.inl q0, (XB1_inl _ _).mpr hq0, Or.inr (Or.inr ⟨Sum.inl e,
            (XB1_inl _ _).mpr he, build_kernel hw hq0 hWF h hh⟩)⟩
        · refine ⟨0, Nat.zero_le _, (soRealize_iff _).mpr ⟨ρ0, ?_⟩⟩
          letI := memBlock.structure ρ0
          refine (realize_phiF _).mpr ?_
          refine Or.inr ⟨Sum.inl q0, (XB1_inl _ _).mpr hq0, Or.inr (Or.inl ?_)⟩
          rw [XCondA_inl, condA_iff' hw hq0 hWF]
          exact hC
      · refine ⟨0, Nat.zero_le _, (soRealize_iff _).mpr ⟨ρ0, ?_⟩⟩
        letI := memBlock.structure ρ0
        refine (realize_phiF _).mpr ?_
        refine Or.inr ⟨Sum.inl q0, (XB1_inl _ _).mpr hq0, Or.inl ?_⟩
        rw [XSafe_inl, XNodup_inl, XArity_iff, XExar_inl, wfs_iff hw hq0]
        exact hWF
    · refine ⟨0, Nat.zero_le _, (soRealize_iff _).mpr ⟨ρ0, ?_⟩⟩
      letI := memBlock.structure ρ0
      refine (realize_phiF _).mpr ?_
      refine Or.inl ⟨fun x => ?_, ?_⟩
      · rcases x with a | k
        · exact XOld_inl a
        · exact k.elim0
      · rw [realize_wfLift ρ0, realize_wf_noNew (Fin.isEmpty')]
        exact hwf
  · rintro ⟨m, -, hφ⟩ ⟨hwf, hH⟩
    obtain ⟨ρ, hφ⟩ := (soRealize_iff m).mp hφ
    letI := memBlock.structure ρ
    replace hφ := (realize_phiF ρ).mp hφ
    rcases hφ with ⟨hold, hnw⟩ | ⟨q, hq, hcase⟩
    · have : IsEmpty (Fin m) := ⟨fun k => XOld_inr k (hold (Sum.inr k))⟩
      rw [realize_wfLift ρ, realize_wf_noNew this] at hnw
      exact hnw hwf
    · have hw := wf_of_wellFormed hwf
      rcases q with q0 | k
      · have hq0 : SQry q0 := (XB1_inl _ _).mp hq
        obtain ⟨hWF, hC, hN⟩ := (holds_iff hw hq0).mp hH
        rcases hcase with h1 | h2 | ⟨e, he, hK⟩
        · apply h1
          rw [XSafe_inl, XNodup_inl, XArity_iff, XExar_inl, wfs_iff hw hq0]
          exact hWF
        · apply h2
          rw [XCondA_inl, condA_iff' hw hq0 hWF]
          exact hC
        · rcases e with e | k
          · exact hN e ((XB1_inl _ _).mp he) (extract hw hq0 ρ hWF hK)
          · exact XB1_inr _ k he
      · exact XB1_inr _ k hq

end Main

/-- **Membership**: the complement of the problem is in NEXPTIME. -/
theorem compl_mem_NEXPTIME : (Spec.wellFormed ⊓ Spec.problem)ᶜ ∈ NEXPTIME := by
  rw [mem_NEXPTIME_iff_sigmaSONewExpDefinable]
  refine ⟨2, 2, memBlock, phiF, ?_⟩
  intro A _ _ _
  letI := Fintype.ofFinite A
  change ¬ (Spec.wellFormed A ∧ Spec.Holds A) ↔ _
  exact compl_iff

/-- **Membership**: the problem is in coNEXPTIME. -/
theorem mem_coNEXPTIME : (Spec.wellFormed ⊓ Spec.problem) ∈ coNEXPTIME :=
  compl_mem_NEXPTIME

end Gen
