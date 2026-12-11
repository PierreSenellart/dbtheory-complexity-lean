import Proof.Card

/-!
# The output structures are well-formed
-/

open FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ThmNine

section WF

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

theorem isLinOrd_out (hlin : IsLinOrd (BWLe (A := A))) :
    IsLinOrd (Spec.PSLe (A := interp.MapRel A)) := by
  obtain ⟨hr, ht, ha, htot⟩ := hlin
  refine ⟨fun x => ?_, fun x y z hxy hyz => ?_, fun x y hxy hyx => ?_, fun x y => ?_⟩
  · rw [le_iff]
    refine Or.inr ⟨rfl, ?_⟩
    split_ifs
    · exact hr _
    · exact le_refl _
  · rw [le_iff] at hxy hyz ⊢
    unfold LeP at hxy hyz ⊢
    rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
    · exact Or.inl (h1.trans h2)
    · rw [← e2]; exact Or.inl h1
    · rw [e1]; exact Or.inl h2
    · refine Or.inr ⟨e1.trans e2, ?_⟩
      rw [← e1] at h2
      split_ifs at h1 h2 ⊢ with hh
      · exact ht _ _ _ h1 h2
      · exact le_trans h1 h2
  · rw [le_iff] at hxy hyx
    unfold LeP at hxy hyx
    rcases hxy with h1 | ⟨e1, h1⟩
    · rcases hyx with h2 | ⟨e2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · rw [e2] at h1; exact absurd h1 (lt_irrefl _)
    · rcases hyx with h2 | ⟨-, h2⟩
      · rw [e1] at h2; exact absurd h2 (lt_irrefl _)
      · refine out_ext_iff.mpr ⟨e1, ?_⟩
        rw [← e1] at h2
        split_ifs at h1 h2
        · exact ha _ _ h1 h2
        · exact le_antisymm h1 h2
  · rw [le_iff, le_iff]
    unfold LeP
    rcases lt_trichotomy (tag x).idx (tag y).idx with h | h | h
    · exact Or.inl (Or.inl h)
    · have e := Tg.idx_injective h
      rw [← e]
      split_ifs
      · rcases htot (pt x) (pt y) with h' | h'
        · exact Or.inl (Or.inr ⟨rfl, h'⟩)
        · exact Or.inr (Or.inr ⟨rfl, h'⟩)
      · rcases le_total (pt x) (pt y) with h' | h'
        · exact Or.inl (Or.inr ⟨rfl, h'⟩)
        · exact Or.inr (Or.inr ⟨rfl, h'⟩)
    · exact Or.inr (Or.inl h)

theorem num1_shape (t t' : Tg) (a a' : A) (h : Num1P t t' a a') : t.IsCol ∧ ¬ t'.IsCol := by
  cases t <;> cases t' <;> simp_all [Num1P, Tg.IsCol, Tg.idx]
theorem den1_shape (t t' : Tg) (a a' : A) (h : Den1P t t' a a') : t.IsCol ∧ ¬ t'.IsCol := by
  cases t <;> cases t' <;> simp_all [Den1P, Tg.IsCol, Tg.idx]
theorem num2_shape (t t' : Tg) (a a' : A) (h : Num2P t t' a a') : t.IsCol ∧ ¬ t'.IsCol := by
  cases t <;> cases t' <;> simp_all [Num2P, Tg.IsCol, Tg.idx]
theorem den2_shape (t t' : Tg) (a a' : A) (h : Den2P t t' a a') : t.IsCol ∧ ¬ t'.IsCol := by
  cases t <;> cases t' <;> simp_all [Den2P, Tg.IsCol, Tg.idx]

theorem wf_out (hlin : IsLinOrd (BWLe (A := A))) {a₀ : A} (h₀ : IsBot a₀) :
    Spec.WF (interp.MapRel A) := by
  refine ⟨isLinOrd_out hlin, fun x => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x p => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun x hx => ?_⟩
  · rw [col_iff, posn_iff, not_not]
  · rw [neg1_iff] at h; rw [col_iff, h]; simp [Tg.IsCol, Tg.idx]
  · rw [neg2_iff] at h; rw [col_iff, h]; simp [Tg.IsCol, Tg.idx]
  · rw [num1_iff] at h; rw [col_iff, posn_iff]; exact num1_shape _ _ _ _ h
  · rw [den1_iff] at h; rw [col_iff, posn_iff]; exact den1_shape _ _ _ _ h
  · rw [num2_iff] at h; rw [col_iff, posn_iff]; exact num2_shape _ _ _ _ h
  · rw [den2_iff] at h; rw [col_iff, posn_iff]; exact den2_shape _ _ _ _ h
  · rw [col_iff] at hx
    simp only [den1_iff, den2_iff]
    have hu : tag (uPt h₀) = .u := rfl
    have hu' : pt (uPt h₀) = a₀ := rfl
    generalize tag x = t at hx
    cases t <;> simp only [Tg.IsCol, Tg.idx] at hx <;> first | omega | skip
    · exact ⟨⟨uPt h₀, by simp [Den1P]⟩,
        ⟨ePt (a₀ := a₀) .e4 (fun _ => trivial), by simp [Den2P, h₀]⟩⟩
    · exact ⟨⟨ePt (a₀ := a₀) .e2 (fun _ => trivial), by simp [Den1P, h₀]⟩,
        ⟨uPt h₀, by simp [Den2P]⟩⟩
    · exact ⟨⟨ePt (a₀ := a₀) .e2 (fun _ => trivial), by simp [Den1P, h₀]⟩,
        ⟨uPt h₀, by simp [Den2P]⟩⟩
    · exact ⟨⟨ePt (a₀ := a₀) .e3 (fun _ => trivial), by simp [Den1P, h₀]⟩,
        ⟨uPt h₀, by simp [Den2P]⟩⟩

end WF

end ThmNine
