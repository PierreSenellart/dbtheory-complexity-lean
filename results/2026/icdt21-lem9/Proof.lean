import Spec
import Proof.Member
import Proof.Hard

/-!
# Lemma 9: satisfiability of CCQ= is coNP-complete

* **Membership** (`CcqProof.mem_coNP`). A well-formed ccq= is satisfiable iff the
  canonical assignment, which collapses the classes of the equalities of `Φ₁`, satisfies
  the (in)equalities and no `Φ₃ⁱ` maps homomorphically into the canonical database
  (`CcqProof.isYes_iff_canon`). On encoded structures this is a universal second-order
  sentence: the relation variables range over a binary counter (to compare arities with
  numbers of arguments), justified sets of identified slots with a well-founded order
  (to capture the equality closure), and candidate homomorphisms.
* **Hardness** (`CcqProof.hard`). A graph is 3-colorable iff the query
  `Φ₁ = triangle on three constants`, `¬ ∃ z̄ (edges of the graph)` is unsatisfiable;
  this is a relativized ordered first-order reduction from 3-colorability to the
  complement of the problem, and complementing gives coNP-hardness.
-/

namespace CcqProof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- Complementing a relativized ordered reduction. -/
def relCompl {L₁ L₂ : FirstOrder.Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    {P : DecisionProblem L₁} {Q : DecisionProblem L₂} (f : P ≤ʳᶠᵒ[≤] Q) : Pᶜ ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => not_congr (f.correct A) }

/-- **3-colorability reduces to unsatisfiability.** -/
noncomputable def threeCol_reduction : ThreeCol ≤ʳᶠᵒ[≤] (wellFormed ⊓ problem)ᶜ where
  Tag := HTag
  dim := 2
  toRelInterpretation := hInterp
  dom_nonempty A _ _ _ _ :=
    ⟨.na, fun _ => Classical.arbitrary A, by simp [hInterp, hDom]⟩
  correct A _ _ _ _ := by
    change ThreeColorable A ↔ ¬ ((HM A ⊨ wfSentence) ∧ (Spec.read (HM A)).IsYes)
    rw [realize_wfSentence, isYes_H_iff]
    exact ⟨fun h ⟨_, h'⟩ => h' h, fun h => by
      by_contra hc
      exact h ⟨wf_HM, hc⟩⟩

/-- **coNP-hardness.** -/
theorem hard : coNP.Hard (wellFormed ⊓ problem) := by
  refine (hard_piP_succ_iff 0 _).mpr fun Q hQ => ?_
  have hQc : SigmaSODefinable 1 Qᶜ := (piSODefinable_iff_compl 1 Q).mp hQ
  obtain ⟨f⟩ := (hard_sigmaP_succ_iff 0 ThreeCol).mp threeCol_NP_hard Qᶜ hQc
  have g := relCompl (f.trans threeCol_reduction)
  rw [DecisionProblem.compl_compl, DecisionProblem.compl_compl] at g
  exact ⟨g⟩

end CcqProof

theorem main : MainStatement := ⟨CcqProof.mem_coNP, CcqProof.hard⟩
