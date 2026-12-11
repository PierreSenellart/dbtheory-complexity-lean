import Problem

/-!
# Generic facts about maximal common subsequences

* a proper supersequence contains a single insertion (`exists_insert_of_sublist`);
* hence maximality only needs to be checked against single insertions
  (`isMCS_iff_insert`);
* every common subsequence of a nonempty set extends to an MCS
  (`exists_mcs_of_common`).
-/

namespace Problem

open List

theorem IsCommonSubseq.of_sublist {S : Finset Str} {X Y : Str} (h : IsCommonSubseq S Y)
    (hXY : X <+ Y) : IsCommonSubseq S X :=
  fun T hT => hXY.trans (h T hT)

/-- A proper supersequence of `X` contains a supersequence of `X` with exactly one
more symbol. -/
theorem exists_insert_of_sublist :
    ∀ {X Y : Str}, X <+ Y → X ≠ Y → ∃ P Q : Str, ∃ a : ℕ, X = P ++ Q ∧ P ++ a :: Q <+ Y
  | X, [], h, hne => by
    exact absurd (List.sublist_nil.mp h) hne
  | X, y :: Y, h, hne => by
    rcases List.sublist_cons_iff.mp h with h1 | ⟨r, rfl, hr⟩
    · by_cases hXY : X = Y
      · subst hXY
        exact ⟨[], X, y, rfl, List.Sublist.refl _⟩
      · obtain ⟨P, Q, a, hX, hPQ⟩ := exists_insert_of_sublist h1 hXY
        exact ⟨P, Q, a, hX, hPQ.cons y⟩
    · have hrY : r ≠ Y := fun h' => hne (by rw [h'])
      obtain ⟨P, Q, a, hX, hPQ⟩ := exists_insert_of_sublist hr hrY
      refine ⟨y :: P, Q, a, by rw [hX]; rfl, ?_⟩
      exact hPQ.cons_cons y

/-- Maximality against single insertions. -/
theorem isMCS_iff_insert (S : Finset Str) (X : Str) :
    IsMCS S X ↔ IsCommonSubseq S X ∧
      ∀ P Q : Str, ∀ a : ℕ, X = P ++ Q → ¬ IsCommonSubseq S (P ++ a :: Q) := by
  constructor
  · rintro ⟨hc, hmax⟩
    refine ⟨hc, fun P Q a hX hcom => ?_⟩
    have hsub : X <+ P ++ a :: Q := by
      rw [hX]
      exact List.Sublist.append_left (List.sublist_cons_self a Q) P
    have := hmax _ hsub hcom
    have hlen := congrArg List.length this
    rw [hX] at hlen
    simp at hlen
  · rintro ⟨hc, hins⟩
    refine ⟨hc, fun Y hXY hY => ?_⟩
    by_contra hne
    obtain ⟨P, Q, a, hX, hPQ⟩ := exists_insert_of_sublist hXY (Ne.symm hne)
    exact hins P Q a hX (hY.of_sublist hPQ)

/-- Every common subsequence of a nonempty set of strings extends to an MCS. -/
theorem exists_mcs_of_common {S : Finset Str} (hS : S.Nonempty) :
    ∀ {X : Str}, IsCommonSubseq S X → ∃ M, X <+ M ∧ IsMCS S M := by
  obtain ⟨T, hT⟩ := hS
  suffices h : ∀ n, ∀ X : Str, T.length - X.length = n → IsCommonSubseq S X →
      ∃ M, X <+ M ∧ IsMCS S M from fun {X} hX => h _ X rfl hX
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hn hX
    by_cases hm : IsMCS S X
    · exact ⟨X, List.Sublist.refl _, hm⟩
    · have : ∃ Y, X <+ Y ∧ IsCommonSubseq S Y ∧ Y ≠ X := by
        by_contra hno
        push Not at hno
        exact hm ⟨hX, fun Y h1 h2 => hno Y h1 h2⟩
      obtain ⟨Y, hXY, hY, hne⟩ := this
      have hlt : X.length < Y.length := by
        rcases Nat.lt_or_ge X.length Y.length with h | h
        · exact h
        · exact absurd (hXY.eq_of_length (le_antisymm hXY.length_le h)).symm hne
      have hYT : Y.length ≤ T.length := (hY T hT).length_le
      obtain ⟨M, hYM, hM⟩ := ih (T.length - Y.length) (by omega) Y rfl hY
      exact ⟨M, hXY.trans hYM, hM⟩

end Problem
