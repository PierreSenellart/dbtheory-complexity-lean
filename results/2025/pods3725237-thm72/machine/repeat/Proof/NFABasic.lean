import Problem

/-!
# Basic facts about `Problem.NFAData`: runs, languages, alphabets
-/

namespace Problem.NFAData

/-- A run of the NFA from state `s` reading `w` and ending in state `t`. -/
inductive Run (M : NFAData) : ℕ → List ℕ → ℕ → Prop
  | nil (s : ℕ) : Run M s [] s
  | cons {s a t u : ℕ} {w : List ℕ} : (s, a, t) ∈ M.transitions → Run M t w u →
      Run M s (a :: w) u

theorem mem_language_iff (M : NFAData) (w : List ℕ) :
    w ∈ M.language ↔ ∃ s ∈ M.initial, ∃ t ∈ M.final, M.Run s w t := by
  simp only [language, NFA.accepts_iff_exists_path]
  constructor
  · rintro ⟨s, hs, t, ht, ⟨p⟩⟩
    refine ⟨s, hs, t, ht, ?_⟩
    clear hs ht
    induction p with
    | nil s => exact .nil s
    | cons t s u a x h _ ih => exact .cons h ih
  · rintro ⟨s, hs, t, ht, hr⟩
    refine ⟨s, hs, t, ht, ?_⟩
    clear hs ht
    induction hr with
    | nil s => exact ⟨.nil s⟩
    | cons h _ ih => exact ⟨.cons _ _ _ _ _ h ih.some⟩

theorem Run.letters_lt {M : NFAData} {n : ℕ} (hM : M.OverAlphabet n) {s t : ℕ} {w : List ℕ}
    (h : M.Run s w t) : ∀ a ∈ w, a < n := by
  induction h with
  | nil => simp
  | cons ht _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hM _ ht
    · exact ih a ha

theorem letters_lt_of_mem_language {M : NFAData} {n : ℕ} (hM : M.OverAlphabet n) {w : List ℕ}
    (h : w ∈ M.language) : ∀ a ∈ w, a < n := by
  obtain ⟨s, -, t, -, hr⟩ := (mem_language_iff M w).mp h
  exact hr.letters_lt hM

theorem OverAlphabet.mono {M : NFAData} {n n' : ℕ} (h : M.OverAlphabet n) (hn : n ≤ n') :
    M.OverAlphabet n' := fun t ht => lt_of_lt_of_le (h t ht) hn

/-- The NFA recognizing the single one-letter word `[a]`. -/
def letter (a : ℕ) : NFAData := ⟨[(0, a, 1)], [0], [1]⟩

theorem mem_letter_language (a : ℕ) (w : List ℕ) : w ∈ (letter a).language ↔ w = [a] := by
  rw [mem_language_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hr⟩
    simp only [letter, List.mem_singleton] at hs ht
    subst hs ht
    cases hr with
    | cons h1 h2 =>
      simp only [letter, List.mem_singleton, Prod.mk.injEq] at h1
      obtain ⟨-, rfl, rfl⟩ := h1
      cases h2 with
      | nil => rfl
      | cons h3 _ => simp [letter] at h3
  · rintro rfl
    exact ⟨0, by simp [letter], 1, by simp [letter], .cons (by simp [letter]) (.nil 1)⟩

theorem letter_overAlphabet {a n : ℕ} (h : a < n) : (letter a).OverAlphabet n := by
  intro t ht
  simp only [letter, List.mem_singleton] at ht
  subst ht
  exact h

end Problem.NFAData
