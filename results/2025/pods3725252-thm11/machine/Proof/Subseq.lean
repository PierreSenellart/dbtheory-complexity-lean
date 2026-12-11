import Proof.Defs

/-! # Generic facts on subsequences, and correctness of the Boolean tests -/

open scoped List

namespace AMCS

theorem cons_sublist_cons_of_ne {a b : ℕ} {X T : List ℕ} (h : b ≠ a) :
    b :: X <+ a :: T ↔ b :: X <+ T := by
  rw [List.sublist_cons_iff]
  constructor
  · rintro (h' | ⟨r, hr, -⟩)
    · exact h'
    · exact absurd (List.cons.inj hr).1 h
  · exact Or.inl

theorem foldl_subStep_eq_nil_iff (T X : List ℕ) : T.foldl subStep X = [] ↔ X <+ T := by
  induction T generalizing X with
  | nil => simp
  | cons a T ih =>
    rw [List.foldl_cons, ih]
    cases X with
    | nil => simp [subStep]
    | cons b X =>
      by_cases hb : b = a
      · subst hb; simp [subStep]
      · have : subStep (b :: X) a = b :: X := by simp [subStep, hb]
        rw [this, cons_sublist_cons_of_ne hb]

theorem isSub_iff (X T : List ℕ) : isSub X T = true ↔ X <+ T := by
  rw [isSub, List.isEmpty_iff, foldl_subStep_eq_nil_iff]

/-- Common subsequence of the strings of a list. -/
def CommonL (Sl : List (List ℕ)) (X : List ℕ) : Prop := ∀ T ∈ Sl, X <+ T

/-- Maximal common subsequence of the strings of a list. -/
def MCSL (Sl : List (List ℕ)) (X : List ℕ) : Prop :=
  CommonL Sl X ∧ ∀ Y, X <+ Y → CommonL Sl Y → Y = X

theorem isCommonB_iff (Sl : List (List ℕ)) (X : List ℕ) :
    isCommonB Sl X = true ↔ CommonL Sl X := by
  simp [isCommonB, isSub_iff, CommonL]

/-- A proper supersequence contains a one-symbol insertion. -/
theorem exists_insert_of_sublist {X Y : List ℕ} (h : X <+ Y) (hne : X ≠ Y) :
    ∃ k ≤ X.length, ∃ a ∈ Y, X.take k ++ a :: X.drop k <+ Y := by
  induction h with
  | slnil => exact absurd rfl hne
  | @cons l₁ l₂ a h _ =>
    exact ⟨0, Nat.zero_le _, a, List.mem_cons_self, by simpa using h.cons_cons a⟩
  | @cons_cons l₁ l₂ a h ih =>
    obtain ⟨k, hk, b, hb, hs⟩ := ih (fun h' => hne (h' ▸ rfl))
    exact ⟨k + 1, by simpa using hk, b, List.mem_cons_of_mem _ hb, by simpa using hs.cons_cons a⟩

theorem sublist_insert (X : List ℕ) (k a : ℕ) : X <+ X.take k ++ a :: X.drop k := by
  conv_lhs => rw [← List.take_append_drop k X]
  exact List.Sublist.append_left (List.sublist_cons_self _ _) _

theorem isMCSB_iff (Sl : List (List ℕ)) (X : List ℕ) : isMCSB Sl X = true ↔ MCSL Sl X := by
  simp only [isMCSB, Bool.and_eq_true, List.isEmpty_eq_false_iff,
    isCommonB_iff, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨⟨hne, hc⟩, hins⟩
    refine ⟨hc, fun Y hXY hY => ?_⟩
    by_contra hYX
    obtain ⟨k, hk, a, ha, hs⟩ := exists_insert_of_sublist hXY (Ne.symm hYX)
    obtain ⟨T, Sl', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hT : a ∈ T := (hY T List.mem_cons_self).subset ha
    have := hins k (by omega) a hT
    rw [← Bool.not_eq_true, isCommonB_iff] at this
    exact this fun T' hT' => hs.trans (hY T' hT')
  · rintro ⟨hc, hmax⟩
    refine ⟨⟨?_, hc⟩, fun k _ a _ => ?_⟩
    · rintro rfl
      have := hmax (X ++ [0]) (List.sublist_append_left _ _) (fun T hT => by simp at hT)
      simpa using congrArg List.length this
    · rw [← Bool.not_eq_true, isCommonB_iff]
      intro hY
      have := hmax _ (sublist_insert X k a) hY
      have hl := congrArg List.length this
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at hl
      omega

end AMCS
