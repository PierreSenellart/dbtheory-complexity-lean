import Proof.HInterp

/-!
# PSPACE-hardness, for the word `w = 0`

QSAT reduces to linear FC-Datalog model checking over the fixed word `0`, by the relativized
ordered interpretation `qInterp` (an adaptation of the paper's Lemma 3.16: the fixed word has
the two factors `ε` and `0`, read as Boolean values).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity

namespace FCProof

open Tag LinkR Classical

/-- The fixed part: the alphabet `{0}` and the word `0`. -/
def q1 : Problem.Param := ⟨1, [0]⟩

theorem q1_w : q1.w = [0] := rfl

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem ans_eq_av (hq : QsatWf A) {s : Out A} (hs : IsAns s) : s = av := by
  have h1 : s.1.1 = tAns := out_isAns.mp hs
  exact out_ext (by rw [av_val hq]; exact Prod.ext h1 (eq_c0 (h1 ▸ s.2.2.2) rfl))

theorem out_correct :
    QSAT A ↔ (Spec.wellFormed q1 ⊓ Spec.problem q1) (Out A) := by
  rw [DecisionProblem.min_holds, Spec.wellFormed, DecisionProblem.ofSentence_holds,
    realize_wfSentence]
  change QsatHolds A ↔ _
  by_cases hq : QsatWf A
  · rw [problem_iff_elemYes (out_wf hq) q1, ElemYes]
    constructor
    · rintro ⟨-, hw⟩
      exact ⟨out_wf hq, out_boolR hq, out_linR hq, av, by rw [out_isAns, av_val hq],
        (Ans_iff hq).mpr hw⟩
    · rintro ⟨-, -, -, s, hs, hd⟩
      rw [ans_eq_av hq hs] at hd
      exact ⟨hq, (Ans_iff hq).mp hd⟩
  · constructor
    · rintro ⟨h, -⟩; exact absurd h hq
    · rintro ⟨hw, -⟩
      obtain ⟨x, hx, -⟩ := hw.ans_ex
      have h1 : x.1.1 = tAns := out_isAns.mp hx
      rcases x.2.1 with h | h
      · rw [h1] at h; cases h
      · exact absurd h hq

end FCProof

open FCProof in
/-- **QSAT reduces to the problem**, for the word `0`. -/
noncomputable def qsat_reduction :
    QSAT ≤ʳᶠᵒ[≤] (Spec.wellFormed q1 ⊓ Spec.problem q1) where
  Tag := Tag
  dim := 3
  toRelInterpretation := qInterp
  dom_nonempty A _ _ _ _ := by
    letI := Fintype.ofFinite A
    exact ⟨Tag.tU, fun _ => mn A, (realize_domF Tag.tU _).mpr ⟨Or.inl rfl, trivial, fun _ _ => rfl⟩⟩
  correct A _ _ _ _ := by
    letI := Fintype.ofFinite A
    rw [(Spec.wellFormed q1 ⊓ Spec.problem q1).iso_invariant qEquiv]
    exact out_correct

/-- **Hardness**: the problem is PSPACE-hard for the word `0`. -/
theorem fc_PSPACE_hard :
    PSPACE.Hard (Spec.wellFormed FCProof.q1 ⊓ Spec.problem FCProof.q1) :=
  PSPACE.hard_of_relOrderedReduction qsat_reduction qsat_PSPACE_hard
