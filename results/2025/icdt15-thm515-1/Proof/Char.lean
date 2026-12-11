import Proof.Abstract

/-!
# The problem on well-formed structures

On a finite structure satisfying `WFCore` without `bad` elements, `Spec.problem` is `AbsYes`.
-/

namespace EDF
open Problem Spec FirstOrder Language DescriptiveComplexity

theorem problem_iff_absYes (B : Type) [L.Structure B] [Finite B] (hwf : WFCore B)
    (hnb : ∀ a : B, ¬ EFBad a) : problem B ↔ AbsYes B := by
  classical
  have : Fintype B := Fintype.ofFinite B
  let S := FinPresentation.ofStructure (L := L) B
  let g : B ≃[L] Fin S.card := FinPresentation.equivOfStructure B
  have hnb' : ∀ a : Fin S.card, ¬ EFBad a := by
    intro a ha
    refine hnb (g.symm a) ?_
    have := (relMap_iso₁ g.symm _ a).2 ha
    exact this
  have hwf' : WFCore (Fin S.card) := by
    have hW : wellFormed B := (wellFormed_iff B).2 (Or.inr hwf)
    rcases (wellFormed_iff _).1 ((wellFormed.iso_invariant g).1 hW) with ⟨a, ha⟩ | h
    · exact absurd ha (hnb' a)
    · exact h
  obtain ⟨q, hqe, hqq, -⟩ := hwf'.2.2.2.2.1
  have hr := rep_build hwf' ⟨hqe, hqq⟩ hnb'
  have hrB := rep_iso g.symm hr
  rw [← isYes'_iff_absYes hrB, ← isYes_iff_isYes']
  exact ⟨fun ⟨x, hx, hy⟩ => (isYes_iff_of_rep hx hrB).1 hy, fun h => ⟨_, hrB, h⟩⟩

end EDF
