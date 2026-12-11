import Proof.Red.Main

/-!
# Membership in NP

The ordered first-order reduction from `WhyMultiplicity_ALL[Q]` to hyperflows, which are in NP
by definition.
-/

set_option linter.unusedSectionVars false

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Problem

/-- **Correctness of the reduction.** -/
theorem correct (q : Param) (A : Type) [(Spec.L q).Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] :
    (Spec.wellFormed q ⊓ Spec.problem q) A ↔ Proof.HF ((interp q).Map A) := by
  haveI : Finite (MA q A) := instFiniteMA
  haveI : Nonempty (MA q A) := ⟨(.root, fun _ => Classical.arbitrary A)⟩
  have hf := hf_iff (A := MA q A)
  refine Iff.trans ?_ hf.symm
  show (A ⊨ Spec.wfSentence q) ∧ Spec.Holds q A ↔ HFSem (MA q A)
  rw [Spec.realize_wfSentence]
  by_cases hG : GuardA q A
  · let ν : A → ℕ := fun a => ((Finite.equivFin A) a : ℕ)
    have hν : Function.Injective ν := fun a b h =>
      (Finite.equivFin A).injective (Fin.ext h)
    have hR := reads_instOf (q := q) ν hν hG.2.2.1
    have h1 : (Spec.WF q A ∧ Spec.Holds q A) ↔ IsYes q (instOf (q := q) ν) :=
      ⟨fun ⟨_, h⟩ => ((Spec.holds_iff_of_reads hν hR).mp h).2,
        fun h => ⟨hG.1, (Spec.holds_iff_of_reads hν hR).mpr ⟨hG.2.1, h⟩⟩⟩
    rw [h1, isYes_iff ν hν hG, tree_iff_hfsem ν hν hG]
  · constructor
    · rintro ⟨hwf, hh⟩
      exact absurd (guard_of_holds hwf hh) hG
    · rintro ⟨-, ⟨p, hp⟩, -⟩
      exact absurd ((hfOne_iff p).mp hp).2.2 hG

/-- **The reduction to hyperflows.** -/
noncomputable def whyToHF (q : Param) : (Spec.wellFormed q ⊓ Spec.problem q) ≤ᶠᵒ[≤] Proof.HF where
  Tag := Tg q
  dim := dimq q
  toInterpretation := interp q
  correct := fun A _ _ _ _ => correct q A

/-- **`WhyMultiplicity_ALL[Q]` is in NP, for every Datalog query `Q`.** -/
theorem mem_NP (q : Param) : (Spec.wellFormed q ⊓ Spec.problem q) ∈ NP :=
  NP.mem_of_orderedReduction (whyToHF q) hf_mem_NP

end Proof.Red
