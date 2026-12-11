import Proof.Gadgets

/-!
# Four-legged languages (Section 5 of the paper)

A language is four-legged with body `x` and legs `A, B, C, D` (all nonempty) when
`AxB ∈ L`, `CxD ∈ L` and `AxD ∉ L`. Lemma 5.5 makes the legs stable (no infix of `AxD` in
`L`), and Theorem 5.3 builds a gadget, with the gadget of Figure 5 when no infix of `CxB` is
in `L`, and that of Figure 6 otherwise.
-/

namespace Res

open Problem

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)}

/-- A word of the language with a nonempty part cut away is not in the language. -/
theorem not_mem_strict (hred : IsReduced Lg) {l p u s : List ℕ} (hl : l ∈ Lg)
    (h : l = p ++ u ++ s) (hne : p ++ s ≠ []) : u ∉ Lg :=
  noInfix_of_strict hred hl h hne u (List.infix_refl u)

theorem exists_concat {l : List ℕ} (h : l ≠ []) : ∃ L b, l = L ++ [b] := by
  rcases List.eq_nil_or_concat' l with h' | h'
  · exact absurd h' h
  · exact h'

/-- An infix of `A ++ x :: D` is inside `x :: D`, inside `A ++ [x]`, or straddles `x`. -/
theorem infix_middle {u A D : List ℕ} {x : ℕ} (h : u <:+: A ++ x :: D) :
    u <:+: x :: D ∨ u <:+: A ++ [x] ∨
      ∃ A1 A2 D1 D2 : List ℕ, A = A2 ++ A1 ∧ D = D1 ++ D2 ∧ A1 ≠ [] ∧ D1 ≠ [] ∧
        u = A1 ++ x :: D1 := by
  obtain ⟨s, t, hst⟩ := h
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · -- `A = s ++ a'` and `u ++ t = a' ++ x :: D`
    rcases List.append_eq_append_iff.mp h2 with ⟨a'', h3, h4⟩ | ⟨c'', h3, h4⟩
    · -- `a' = u ++ a''`: `u` inside `A`
      right; left
      exact ⟨s, a'' ++ [x], by rw [h1, h3]; simp⟩
    · -- `u = a' ++ c''` and `x :: D = c'' ++ t`
      rcases c'' with _ | ⟨y, D1⟩
      · right; left
        exact ⟨s, [x], by rw [h1, h3]; simp⟩
      · simp only [List.cons_append, List.cons.injEq] at h4
        obtain ⟨rfl, hD⟩ := h4
        rcases a' with _ | ⟨z, A1⟩
        · left
          exact ⟨[], t, by rw [h3, hD]; simp⟩
        · rcases D1 with _ | ⟨w, D1'⟩
          · right; left
            exact ⟨s, [], by rw [h1, h3]; simp⟩
          · right; right
            exact ⟨z :: A1, s, w :: D1', t, h1, hD, by simp, by simp, by rw [h3]⟩
  · -- `s = A ++ c'`: `u` inside `x :: D`
    left
    exact ⟨c', t, by rw [h2]; simp⟩

/-- **Lemma 5.5**: four-legged languages have stable legs. -/
theorem stable_legs (hred : IsReduced Lg) {x : ℕ} {A B C D : List ℕ} (hA : A ≠ []) (hB : B ≠ [])
    (hC : C ≠ []) (hD : D ≠ []) (h1 : A ++ x :: B ∈ Lg) (h2 : C ++ x :: D ∈ Lg)
    (h3 : A ++ x :: D ∉ Lg) :
    ∃ A B C D : List ℕ, A ≠ [] ∧ B ≠ [] ∧ C ≠ [] ∧ D ≠ [] ∧ A ++ x :: B ∈ Lg ∧
      C ++ x :: D ∈ Lg ∧ NoInfix Lg (A ++ x :: D) := by
  by_cases hs : NoInfix Lg (A ++ x :: D)
  · exact ⟨A, B, C, D, hA, hB, hC, hD, h1, h2, hs⟩
  simp only [NoInfix, not_forall, not_not] at hs
  obtain ⟨u, hu, huL⟩ := hs
  rcases infix_middle hu with hu' | hu' | ⟨A1, A2, D1, D2, rfl, rfl, hA1, hD1, rfl⟩
  · exfalso
    obtain ⟨p, s, hps⟩ := hu'
    refine not_mem_strict hred h2 (p := C ++ p) (s := s) (by rw [← hps]; simp) ?_ huL
    simp [hC]
  · exfalso
    obtain ⟨p, s, hps⟩ := hu'
    refine not_mem_strict hred h1 (p := p) (s := s ++ B) (by
      rw [show A ++ x :: B = (A ++ [x]) ++ B by simp, ← hps]; simp) ?_ huL
    simp [hB]
  · have hne : A2 ++ D2 ≠ [] := by
      intro h
      rw [List.append_eq_nil_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      exact h3 (by simpa using huL)
    by_cases hD2 : D2 = []
    · subst hD2
      have hA2 : A2 ≠ [] := by simpa using hne
      refine ⟨A1, D1, A2 ++ A1, B, hA1, hD1, by simp [hA1], hB, huL, h1, ?_⟩
      exact noInfix_of_strict hred h1 (p := A2) (s := []) (by simp) (by simpa using hA2)
    · refine ⟨C, D1 ++ D2, A1, D1, hC, by simp [hD1], hA1, hD1, h2, huL, ?_⟩
      exact noInfix_of_strict hred h2 (p := []) (s := D2) (by simp) (by simpa using hD2)

/-- **Theorem 5.3**: a four-legged language has a gadget. -/
theorem fourLegged_gadget (H : LangHyp Sg Lg) {x : ℕ} {A B C D : List ℕ} (hA : A ≠ [])
    (hB : B ≠ []) (hC : C ≠ []) (hD : D ≠ []) (h1 : A ++ x :: B ∈ Lg)
    (h2 : C ++ x :: D ∈ Lg) (h3 : A ++ x :: D ∉ Lg) : Nonempty (Gadget Sg Lg) := by
  obtain ⟨A, B, C, D, hA, hB, hC, hD, h1, h2, hs⟩ := stable_legs H.red hA hB hC hD h1 h2 h3
  obtain ⟨a, al, rfl⟩ := List.exists_cons_of_ne_nil hA
  obtain ⟨de, d, rfl⟩ := exists_concat hD
  by_cases hCB : NoInfix Lg (C ++ x :: B)
  · -- case 1
    obtain ⟨be, b, rfl⟩ := exists_concat hB
    obtain ⟨c, ga, rfl⟩ := List.exists_cons_of_ne_nil hC
    exact ⟨gadget5 H (a := a) (b := b) (c := c) (d := d) (x := x) (al := al) (be := be)
      (ga := ga) (de := de) (by simpa using h1) (by simpa using h2) (by simpa using hs)
      (by simpa using hCB)⟩
  · -- case 2
    simp only [NoInfix, not_forall, not_not] at hCB
    obtain ⟨u, hu, huL⟩ := hCB
    obtain ⟨b, be, rfl⟩ := List.exists_cons_of_ne_nil hB
    obtain ⟨c1, g1, hc1⟩ := List.exists_cons_of_ne_nil hC
    obtain ⟨g2, c2, hc2⟩ := exists_concat hC
    subst hc1
    exact ⟨gadget6 H (a := a) (b := b) (c1 := c1) (c2 := c2) (d := d) (x := x) (al := al)
      (be := be) (g1 := g1) (g2 := g2) (de := de) (by simpa using h1) hc2 (by simpa using h2)
      (by simpa using hs) ⟨u, huL, by simpa using hu⟩⟩

end Res
