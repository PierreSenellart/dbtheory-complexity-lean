import Proof.FOWF
import DescriptiveComplexity.Exponential.GameInterp

/-!
# The reduction from alternating machine acceptance

`red : ATMAcceptSpace ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem)`.
-/

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure ATMSpace

set_option linter.unusedSectionVars false

/-- The sentence guarding the goal atom: the machine is well formed and splits its states. -/
noncomputable def gS : tmaOrd.Sentence := wfS ⊓ blocksSplitS

section Promise

variable {A : Type} [(Language.turingAlt 2).Structure A] [LinearOrder A]

theorem realize_isLinOrdS' : (A ⊨ isLinOrdS) ↔ IsLinOrd (ATMLe (k := 2) (A := A)) := by
  rw [isLinOrdS, IsLinOrd, Sentence.Realize]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_sup, realize_leG, realize_eqG, Sum.elim_inr]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact ⟨fun h a => h fun _ => a, fun h w => h (w 0)⟩
  · exact ⟨fun h a b c hab hbc => h ![a, b, c] ⟨hab, hbc⟩,
      fun h w hw => h (w 0) (w 1) (w 2) hw.1 hw.2⟩
  · exact ⟨fun h a b hab hba => h ![a, b] ⟨hab, hba⟩, fun h w hw => h (w 0) (w 1) hw.1 hw.2⟩
  · exact ⟨fun h a b => h ![a, b], fun h w => h (w 0) (w 1)⟩

theorem realize_wfS' : (A ⊨ wfS) ↔ (atmData 2 A).toTMData.WellFormed := by
  rw [wfS, TMData.WellFormed, Sentence.Realize]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, realize_inpG, realize_blankG, realize_posnG, realize_eqG,
    Sum.elim_inr]
  refine and_congr realize_isLinOrdS' (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · exact ⟨fun ⟨w, hw⟩ => ⟨w 0, hw⟩, fun ⟨p, hp⟩ => ⟨fun _ => p, hp⟩⟩
  · exact ⟨fun h p a b h1 h2 => h ![p, a, b] ⟨h1, h2⟩,
      fun h w hw => h (w 0) (w 1) (w 2) hw.1 hw.2⟩
  · exact ⟨fun ⟨w, hw⟩ => ⟨w 0, hw⟩, fun ⟨b, hb⟩ => ⟨fun _ => b, hb⟩⟩
  · exact ⟨fun h a b ha hb => h ![a, b] ⟨ha, hb⟩, fun h w hw => h (w 0) (w 1) hw.1 hw.2⟩

theorem realize_blocksSplitS' : (A ⊨ blocksSplitS) ↔ (atmData 2 A).BlocksSplit := by
  rw [blocksSplitS, Sentence.Realize]
  simp only [Formula.realize_iAlls, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, realize_blkG, Sum.elim_inr]
  constructor
  · intro h q
    obtain ⟨hone, hnot⟩ := h fun _ => q
    have hblk : ∀ (j : ℕ) (hj : j < 2), (atmData 2 A).Blk j q ↔ RelMap (atmBlk ⟨j, hj⟩) ![q] :=
      fun j hj => ⟨fun ⟨h', hb⟩ => by rwa [Subsingleton.elim h' hj] at hb, fun hb => ⟨hj, hb⟩⟩
    rcases hone with h0 | h1
    · refine ⟨0, by omega, (hblk 0 (by omega)).mpr h0, fun j' hj' => ?_⟩
      obtain ⟨hj2, hb⟩ := hj'
      have : j' = 0 ∨ j' = 1 := by omega
      rcases this with rfl | rfl
      · rfl
      · exact absurd ⟨h0, (hblk 1 (by omega)).mp ⟨hj2, hb⟩⟩ hnot
    · refine ⟨1, by omega, (hblk 1 (by omega)).mpr h1, fun j' hj' => ?_⟩
      obtain ⟨hj2, hb⟩ := hj'
      have : j' = 0 ∨ j' = 1 := by omega
      rcases this with rfl | rfl
      · exact absurd ⟨(hblk 0 (by omega)).mp ⟨hj2, hb⟩, h1⟩ hnot
      · rfl
  · intro h w
    obtain ⟨j, hj2, hj, huniq⟩ := h (w 0)
    have hj01 : j = 0 ∨ j = 1 := by omega
    constructor
    · rcases hj01 with rfl | rfl
      · exact Or.inl hj.2
      · exact Or.inr hj.2
    · rintro ⟨h0, h1⟩
      have e0 : (0 : ℕ) = j := huniq 0 ⟨by omega, h0⟩
      have e1 : (1 : ℕ) = j := huniq 1 ⟨by omega, h1⟩
      omega

theorem realize_gS : (A ⊨ gS) ↔ (atmData 2 A).toTMData.WellFormed ∧ (atmData 2 A).BlocksSplit := by
  unfold gS
  rw [Sentence.realize_inf, realize_wfS', realize_blocksSplitS']

end Promise

/-- **The reduction.** -/
noncomputable def red : ATMAcceptSpace ≤ʳᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := OT
  dim := 4
  toRelInterpretation := interp gS
  dom_nonempty := fun A _ _ _ _ => by
    letI := Fintype.ofFinite A
    have hv : DomS (Mc A) (mn A) (A ⊨ gS) (.atm .hU) (fun _ => mn A) := ⟨trivial, fun _ _ => rfl⟩
    exact ⟨.atm .hU, fun _ => mn A, (realize_domF gS _ _).mpr hv⟩
  correct := fun A _ _ _ _ => by
    letI := Fintype.ofFinite A
    have hrep := represents_inst (A := A) gS
    have e : (A ⊨ gS) = ((atmData 2 A).toTMData.WellFormed ∧ (atmData 2 A).BlocksSplit) :=
      propext realize_gS
    rw [e] at hrep
    have hiff := isYes_inst_iff (Mc A) (mn A) (N0 gS) (N0_inj gS)
    rw [atmAcceptSpace_holds_iff, DecisionProblem.min_holds]
    constructor
    · rintro ⟨hwf, hsp, hacc⟩
      refine ⟨Spec.realize_wfSentence.mpr (wf_B gS), _, hrep, hiff.mpr ⟨⟨hwf, hsp⟩, hacc⟩⟩
    · rintro ⟨-, t, ht, hy⟩
      obtain ⟨⟨hwf, hsp⟩, hacc⟩ := hiff.mp ((Spec.represents_isYes ht hrep).mp hy)
      exact ⟨hwf, hsp, hacc⟩

end Proof
