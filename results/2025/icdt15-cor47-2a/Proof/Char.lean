import Proof.Bridge2

/-!
# The problem on structures, characterized

`(wellFormed ⊓ problem) A ↔ WFProp A ∧ SYes A` on finite nonempty structures.
-/

namespace Char

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

theorem exists_reads (A : Type) [L.Structure A] [Finite A] (hW : WFProp A) :
    ∃ x, Reads A x := by
  have : Fintype A := Fintype.ofFinite A
  let g := FinPresentation.ofStructure (L := L) A
  have e := FinPresentation.equivOfStructure (L := L) A
  have hW' : WFProp (Fin g.card) := by
    rw [← realize_wfSentence] at hW ⊢
    exact (wellFormed.iso_invariant e).mp hW
  exact ⟨dInst g, (reads_e e _).mp (reads_dInst hW')⟩

theorem holds_iff (A : Type) [L.Structure A] [Finite A] [Nonempty A] :
    (wellFormed ⊓ problem) A ↔ WFProp A ∧ SY.SYes (A := A) := by
  rw [DecisionProblem.min_holds]
  change A ⊨ wfSentence ∧ problem A ↔ _
  rw [realize_wfSentence]
  constructor
  · rintro ⟨hW, hP⟩
    obtain ⟨x, hx⟩ := exists_reads A hW
    exact ⟨hW, (Bridge.isYes_iff_sYes hW hx).mp ((problem_iff_of_reads hx).mp hP)⟩
  · rintro ⟨hW, hS⟩
    obtain ⟨x, hx⟩ := exists_reads A hW
    exact ⟨hW, (problem_iff_of_reads hx).mpr ((Bridge.isYes_iff_sYes hW hx).mpr hS)⟩

end Char
