import Spec
import Proof.Final

/-!
# Theorem 6.2, second sentence

There is a fixed alphabet (here `Fin 10`) such that deciding whether a Boolean CRPQ
with four variables is equivalent to a Boolean CRPQ with a single atom is
EXPSPACE-hard.

The proof follows Figueira, Morvan, Romero: a reduction from the (complement of the)
tiling of a corridor of exponential width — the problem behind Figueira's Lemma 8 and
Proposition 6.1 — to the containment `K ⊆ Σ* (⋂ⱼ Lⱼ) Σ*`, then Claims E.1 and E.2
(`Proof.yes_of_contain`, `Proof.not_yes`) for the query
`x₀ —K→ y₀ ∧ x₀ —Σ*→ x ∧ ⋀ⱼ x —Lⱼ→ y ∧ y —Σ*→ y₀`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

section Correct

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

instance finite_B : Finite (B A) := interp.mapRel_finite A

instance finite_JL : Finite (JL A) := Subtype.finite

theorem nil_not_KL : [] ∉ KL A := by
  rw [KL, mem_comap_accepts, List.map_nil, mem_KNFA]
  exact nil_not_KSet

/-- **Correctness of the reduction.** -/
theorem correct : (WideCorridorᶜ) A ↔ (Spec.wellFormed 10 ⊓ Spec.problem 10) (interp.MapRel A) := by
  rw [DecisionProblem.min_holds]
  change ¬WideCorridor A ↔ Spec.wellFormed 10 (B A) ∧ Spec.Yes 10 (B A)
  simp only [Spec.wellFormed_holds, true_and]
  constructor
  · intro hwc
    refine yes_of_contain Kd Kd_lang sat_iff overAlph card_vars (fun u hu => ?_)
    by_contra hno
    exact hwc (dec hu hno)
  · intro hy hwc
    obtain ⟨u, hu, hno, v, hv, hvne, hv'⟩ := enc hwc
    haveI : Fintype (JL A) := Fintype.ofFinite _
    exact not_yes nil_not_KL sat_iff u hu hno v hv hvne hv' hy

end Correct

/-- **The reduction.** -/
noncomputable def red : RelOrderedFOReduction (WideCorridorᶜ) (Spec.wellFormed 10 ⊓ Spec.problem 10) where
  Tag := Tag
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => ⟨Tag.aK, fun _ => Classical.arbitrary A,
    (dom_iff _ _).mpr (by simp [domG, Gd.sem])⟩
  correct := fun _ _ _ _ _ => correct

/-- Complementing both sides of a reduction. -/
def complRed {L L' : FirstOrder.Language.{0, 0}} [L.IsRelational] [L'.IsRelational] {P : DecisionProblem L}
    {Q : DecisionProblem L'} (f : Pᶜ ≤ʳᶠᵒ[≤] Q) : P ≤ʳᶠᵒ[≤] Qᶜ :=
  letI := f.tagFinite
  { Tag := f.Tag
    dim := f.dim
    toRelInterpretation := f.toRelInterpretation
    dom_nonempty := f.dom_nonempty
    correct := fun A _ _ _ _ => by
      have := f.correct A
      change ¬P A ↔ _ at this
      change P A ↔ ¬_
      rw [← this, not_not] }

/-- **The complement of the wide corridor is EXPSPACE-hard.** -/
theorem wcc_hard : EXPSPACE.Hard (WideCorridorᶜ) := by
  have h : EXPSPACE.Hard WideCorridor := wideCorridor_EXPSPACE_hard
  unfold EXPSPACE ComplexityClass.ofMem at h ⊢
  dsimp only at h ⊢
  rw [cofinalHard_iff] at h ⊢
  intro L'' _ Q hQ
  obtain ⟨f⟩ := h Qᶜ ((mem_EXPSPACE_compl_iff Q).mpr hQ)
  exact ⟨complRed f⟩

end Proof

theorem main : MainStatement :=
  ⟨10, EXPSPACE.hard_of_relOrderedReduction Proof.red Proof.wcc_hard⟩
