import Proof.Main

/-!
# The ordered FO reduction from 3-colorability, and Theorem 7.4 (minimal sufficient reasons)
-/

set_option linter.unusedSectionVars false

namespace KMSR

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {m : ℕ} {A : Type} [Language.graph.Structure A] [LinearOrder A]

section Holds

variable {o : A} (ho : IsMin' o) [Fintype A] (hm : 2 ≤ m)
include ho hm

theorem inX_eq (hL : NoLoop A) (c : (interp m).Map A) : MSInX c ↔ c = swC m o := by
  rw [msInX_iff]
  obtain ⟨t, w⟩ := c
  rw [swC, map_eq_iff]
  cases t <;> simp [InXS, hL, isC_iff ho, cst, fun2_eq_iff]

theorem card_points : 2 * m - 1 ≤ Nat.card {a : (interp m).Map A // IsPoint a} := by
  let g : Fin m ⊕ Fin m → {a : (interp m).Map A // IsPoint a} := fun j =>
    match j with
    | .inl h => fpP ho h
    | .inr h => mpP ho h
  have hg : Function.Injective g := by
    intro a b e
    have e' := congrArg Subtype.val e
    rcases a with h | h <;> rcases b with h' | h' <;>
      simp [g, fpP, mpP, posP, mirP, map_eq_iff] at e' <;> rw [e']
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_sum, Nat.card_fin] at this
  omega

theorem holds_iff (hL : NoLoop A) :
    Holds ((interp m).Map A) (2 * m - 1) ↔ ThreeColorable A := by
  have hm1 : 1 ≤ m := by omega
  have hx : ∀ c : (interp m).Map A, ¬ MSXbit c := fun c => msXbit_iff c
  have hclsx : ¬ Classifies (2 * m - 1) (fun c : (interp m).Map A => MSXbit c) :=
    not_cls_of_sw ho hL hm1 _ (hx _)
  have hswX : swC m o ∈ {c : (interp m).Map A | MSInX c} := (inX_eq ho hm hL _).mpr rfl
  constructor
  · rintro ⟨-, -, hmin⟩
    by_contra hnc
    apply hmin
    refine ⟨∅, ?_, ?_⟩
    · exact Set.empty_ssubset.mpr ⟨_, hswX⟩
    · intro z _
      constructor
      · intro hz
        exact absurd (colorable_of_cls ho hL hm z hz) hnc
      · intro h
        exact absurd h hclsx
  · rintro ⟨χ, hχ⟩
    refine ⟨card_points ho hm, ?_, ?_⟩
    · intro z hz
      have hzs : ¬ z (swC m o) := by
        have := hz (swC m o) (dim_swC ho hL) hswX
        rw [this]
        exact hx _
      exact iff_of_false (not_cls_of_sw ho hL hm1 z hzs) hclsx
    · rintro ⟨Y, hY, hsuff⟩
      have hsY : swC m o ∉ Y := by
        intro hs
        obtain ⟨c, hcX, hcY⟩ := Set.exists_of_ssubset hY
        rw [Set.mem_ofPred_eq, inX_eq ho hm hL] at hcX
        exact hcY (hcX ▸ hs)
      have hagree : Agree Y (zW (m := m) χ) := by
        intro c _ hcY
        have hcX := hY.1 hcY
        rw [Set.mem_ofPred_eq, inX_eq ho hm hL] at hcX
        exact absurd (hcX ▸ hcY) hsY
      exact hclsx ((hsuff _ hagree).mp (cls_of_colorable ho hL hm χ hχ))

end Holds

theorem correct (m : ℕ) (hm : 2 ≤ m) (A : Type) [Language.graph.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] :
    ThreeColorable A ↔ WFCond ((interp m).Map A) ∧ Holds ((interp m).Map A) (2 * m - 1) := by
  have := Fintype.ofFinite A
  obtain ⟨o, ho⟩ := Finite.exists_min (fun a : A => a)
  have ho' : IsMin' o := ho
  constructor
  · intro hc
    have hL : NoLoop A := by
      obtain ⟨χ, hχ⟩ := hc
      intro v hv
      exact hχ v v hv rfl
    exact ⟨wf_of_noLoop ho' hL, (holds_iff ho' hm hL).mpr hc⟩
  · rintro ⟨hwf, hh⟩
    obtain ⟨c, hc⟩ := hwf.1
    exact (holds_iff ho' hm (noLoop_of_dim hc)).mp hh

end KMSR

open KMSR in
/-- The ordered first-order reduction from 3-colorability. -/
noncomputable def threeCol_red (q : Problem.Param) :
    DescriptiveComplexity.OrderedFOReduction DescriptiveComplexity.ThreeCol
      (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := KT ((q.val + 1) / 2)
  dim := 2
  toInterpretation := interp ((q.val + 1) / 2)
  correct A _ _ _ _ := by
    obtain ⟨⟨r, hr⟩, h3⟩ := q.2
    have hm : 2 ≤ (q.val + 1) / 2 := by omega
    have hk : q.val = 2 * ((q.val + 1) / 2) - 1 := by omega
    show DescriptiveComplexity.ThreeColorable A ↔
      (_ ⊨ Spec.wfSentence q) ∧ Spec.Holds _ q.val
    rw [Spec.realize_wfSentence]
    have h := correct _ hm A
    rw [← hk] at h
    exact h
