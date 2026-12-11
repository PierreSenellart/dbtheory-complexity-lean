import Problem

/-!
# Basic facts about regular expressions over `ℕ`
-/

namespace ProofRegex

open RegularExpression

abbrev RE := RegularExpression ℕ

@[simp] theorem mem_zero (w : List ℕ) : w ∈ (RegularExpression.zero : RE).matches' ↔ False := by
  change w ∈ (0 : Language ℕ) ↔ False
  simp

@[simp] theorem mem_epsilon (w : List ℕ) :
    w ∈ (RegularExpression.epsilon : RE).matches' ↔ w = [] := by
  change w ∈ (1 : Language ℕ) ↔ _
  exact Language.mem_one w

@[simp] theorem mem_char (a : ℕ) (w : List ℕ) : w ∈ (char a : RE).matches' ↔ w = [a] := by
  change w ∈ ({[a]} : Set (List ℕ)) ↔ _
  simp

@[simp] theorem mem_plus (r s : RE) (w : List ℕ) :
    w ∈ (plus r s).matches' ↔ w ∈ r.matches' ∨ w ∈ s.matches' := by
  change w ∈ r.matches' + s.matches' ↔ _
  exact Language.mem_add _ _ _

@[simp] theorem mem_comp (r s : RE) (w : List ℕ) :
    w ∈ (comp r s).matches' ↔ ∃ a ∈ r.matches', ∃ b ∈ s.matches', a ++ b = w := by
  change w ∈ r.matches' * s.matches' ↔ _
  exact Language.mem_mul

@[simp] theorem mem_star (r : RE) (w : List ℕ) :
    w ∈ (star r).matches' ↔ ∃ L : List (List ℕ), w = L.flatten ∧ ∀ y ∈ L, y ∈ r.matches' := by
  rw [matches'_star]
  exact Language.mem_kstar

theorem letters_of_over {A : Finset ℕ} :
    ∀ (r : RE), Problem.RegexOver A r → ∀ w ∈ r.matches', ∀ a ∈ w, a ∈ A
  | .zero, _, w, hw, _, _ => by simp at hw
  | .epsilon, _, w, hw, a, ha => by simp at hw; subst hw; simp at ha
  | .char c, h, w, hw, a, ha => by
      simp at hw; subst hw; simp at ha; subst ha; exact h
  | .plus r s, h, w, hw, a, ha => by
      simp at hw
      rcases hw with hw | hw
      · exact letters_of_over r h.1 w hw a ha
      · exact letters_of_over s h.2 w hw a ha
  | .comp r s, h, w, hw, a, ha => by
      simp at hw
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      rcases List.mem_append.1 ha with ha | ha
      · exact letters_of_over r h.1 x hx a ha
      · exact letters_of_over s h.2 y hy a ha
  | .star r, h, w, hw, a, ha => by
      simp at hw
      obtain ⟨L, rfl, hL⟩ := hw
      obtain ⟨y, hy, hay⟩ := List.mem_flatten.1 ha
      exact letters_of_over r h y (hL y hy) a hay

theorem regexOver_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    ∀ (r : RE), Problem.RegexOver A r → Problem.RegexOver B r
  | .zero, _ => trivial
  | .epsilon, _ => trivial
  | .char _, h => hAB h
  | .plus r s, h => ⟨regexOver_mono hAB r h.1, regexOver_mono hAB s h.2⟩
  | .comp r s, h => ⟨regexOver_mono hAB r h.1, regexOver_mono hAB s h.2⟩
  | .star r, h => regexOver_mono hAB r h

end ProofRegex
