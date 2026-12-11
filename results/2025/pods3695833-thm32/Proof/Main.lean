import Proof.Dirs

/-!
# The reduction from 3-dimensional matching, and its correctness
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open Classical

section Correct

variable (A : Type) [Language.tripleSys.Structure A] [LinearOrder A]

/-- The interpreted structures are well-formed. -/
theorem wf_map : Spec.WF (interp.Map A) := by
  refine ⟨fun i t ht => ?_, fun i t v w hv hw => ?_, fun t u ht hu hag => ?_⟩
  · exact ⟨valOf t i, (rel_val i t _).mpr ⟨(rel_tup t).mp ht, rfl⟩⟩
  · rw [((rel_val i t v).mp hv).2, ((rel_val i t w).mp hw).2]
  · have ht' := (rel_tup t).mp ht
    have hu' := (rel_tup u).mp hu
    exact eq_of_two ht' hu' (i := 3) (j := 4) (by decide) ((agree_iff ht' hu' 3).mp (hag 3))
      ((agree_iff ht' hu' 4).mp (hag 4))

variable [Fintype A] [Nonempty A]

theorem holds_map_iff :
    Spec.Holds (interp.Map A) ↔ (MM A).card ≤ Spec.weitzmanOn Spec.ham (TT A) := by
  rw [Spec.holds_iff (TT A) (MM A) (fun x => by rw [mem_TT, rel_tup])
    (fun x => by rw [mem_MM, rel_thr])]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, isoPt_mem_TT⟩, h⟩⟩

theorem matching_iff :
    (∃ M : A → A → A → Prop, IsMatchingOn (TSXEl (A := A)) TSYEl TSZEl TSTrip M) ↔
      (MM A).card ≤ Spec.weitzmanOn Spec.ham (TT A) := by
  have h4 : ∀ a ∈ TT A, ∀ b ∈ TT A, a ≠ b → 4 ≤ Spec.ham a b :=
    fun a ha b hb hab => four_le_ham (mem_TT.mp ha) (mem_TT.mp hb) hab
  rw [card_MM]
  have hT := card_TT (A := A)
  constructor
  · rintro ⟨M, hM⟩
    have hsub := indepSet_sub M hM
    have hlow := weitzmanOn_lower Spec.ham (TT A) (indepSet M) h4 hsub
      ⟨_, Finset.mem_insert_self _ _⟩ fun a ha b hb hab =>
        (five_le_ham_iff (mem_TT.mp (hsub ha)) (mem_TT.mp (hsub hb))).mpr
          (indepSet_indep M hM a ha b hb hab)
    rw [card_indepSet M hM, hT] at hlow
    omega
  · intro h
    obtain ⟨I, hIT, -, hI5, hW⟩ := weitzmanOn_upper Spec.ham ham_symm ham_le_five (TT A)
      ⟨_, isoPt_mem_TT⟩
    rw [hT] at hW
    refine no_dir I hIT (fun a ha b hb hab =>
      (five_le_ham_iff (mem_TT.mp (hIT ha)) (mem_TT.mp (hIT hb))).mp (hI5 a ha b hb hab)) ?_
    omega

end Correct

theorem correct (A : Type) [Language.tripleSys.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] :
    ThreeDimMatching A ↔ (Spec.wellFormed ⊓ Spec.problem) (interp.Map A) := by
  have : Fintype A := Fintype.ofFinite A
  rw [DecisionProblem.min_holds]
  change HasThreeDimMatching A ↔ interp.Map A ⊨ Spec.wfSentence ∧ Spec.Holds (interp.Map A)
  rw [Spec.realize_wfSentence, holds_map_iff, ← matching_iff, HasThreeDimMatching]
  exact ⟨fun h => ⟨wf_map A, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩

/-- The ordered first-order reduction from 3-dimensional matching. -/
noncomputable def reduction : ThreeDimMatching ≤ᶠᵒ[≤] (Spec.wellFormed ⊓ Spec.problem) where
  Tag := Tg
  dim := 3
  toInterpretation := interp
  correct := fun A _ _ _ _ => correct A

end Proof
