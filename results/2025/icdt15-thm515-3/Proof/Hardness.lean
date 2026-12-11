import Proof.HardWord
import DescriptiveComplexity.Problems.Qbf

/-!
# `Π₂ᵖ`-hardness

The reduction from `QBFPi 2` (`∀∃` quantified Boolean formulas, `Π₂ᵖ`-complete)
to `⪯^edit-dist`-repair verification on words.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace PF

namespace HW

open WP Hard

theorem leaves_main_pos : 0 < (leaves {0} mainProg).length := by
  simp [mainProg, catL, leaves]

/-- **The reduction.** -/
noncomputable def reduction : RelOrderedFOReduction (QBFPi 2) (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tag mainProg
  dim := 6
  toRelInterpretation := interp mainProg
  dom_nonempty := by
    intro A _ _ _ _
    classical
    have := Fintype.ofFinite A
    obtain ⟨m, -, hm⟩ := (Finset.univ : Finset A).exists_min_image id Finset.univ_nonempty
    let sorted : List A := (Finset.univ : Finset A).sort (· ≤ ·)
    have hall : ∀ a, a ∈ sorted := fun a => by simp [sorted]
    refine ⟨⟨0, leaves_main_pos⟩, fun _ => m, ?_⟩
    show (domF (leafOf mainProg ⟨0, leaves_main_pos⟩)).Realize _
    rw [out_dom mainProg A wf_mainProg sorted hall m (fun a => hm a (Finset.mem_univ a))]
    simp [mainProg, catL, enum]
  correct := by
    intro A _ _ _ _
    classical
    have := Fintype.ofFinite A
    obtain ⟨sorted, m, hall, hword, hacc⟩ := out_spec mainProg A wf_mainProg
    rw [DecisionProblem.min_holds]
    have hwf : Spec.wellFormed ((interp mainProg).MapRel A) :=
      (DecisionProblem.ofSentence_holds _ _).mpr (Spec.realize_wfSentence.mpr hword)
    change _ ↔ _ ∧ Spec.Accepts _
    rw [hacc, den_mainProg, Spec.parse_serialize]
    simp only [hwf, true_and]
    symm
    refine Hard.isYes_iff (naming sorted hall) (inst sorted fun _ => m) rfl rfl
      (fun a => mem_candList sorted hall _ a) _ _ rfl rfl rfl rfl
      (fun a => mem_posList sorted hall _ a) (fun a => mem_negList sorted hall _ a)

/-- **`Π₂ᵖ`-hardness.** -/
theorem hard : (PiP 2).Hard (Spec.wellFormed ⊓ Spec.problem) :=
  (PiP 2).hard_of_relOrderedReduction reduction (QBFPi_complete 1).hard

end HW

end PF
