import Problem

/-!
# Regular expressions built from lists

Finite sums and concatenations of regular expressions, character classes, and fixed-length
patterns of character classes, with their languages and letters.
-/

namespace CRPQMin

open RegularExpression

/-- The sum of a list of regular expressions. -/
def sumRE : List (RegularExpression ℕ) → RegularExpression ℕ
  | [] => .zero
  | r :: rs => .plus r (sumRE rs)

/-- The concatenation of a list of regular expressions. -/
def catRE : List (RegularExpression ℕ) → RegularExpression ℕ
  | [] => .epsilon
  | r :: rs => .comp r (catRE rs)

/-- A character class. -/
def charsRE (S : List ℕ) : RegularExpression ℕ := sumRE (S.map .char)

/-- The words of length `L` whose letter at each position `p` lies in `sp p`. -/
def patRE (L : ℕ) (sp : ℕ → List ℕ) : RegularExpression ℕ :=
  catRE ((List.range L).map fun p => charsRE (sp p))

theorem matches'_plus (P Q : RegularExpression ℕ) :
    (RegularExpression.plus P Q).matches' = P.matches' + Q.matches' := rfl

theorem matches'_comp (P Q : RegularExpression ℕ) :
    (RegularExpression.comp P Q).matches' = P.matches' * Q.matches' := rfl

theorem matches'_epsilon' : (RegularExpression.epsilon : RegularExpression ℕ).matches' = 1 := rfl

theorem matches'_zero' : (RegularExpression.zero : RegularExpression ℕ).matches' = 0 := rfl

theorem mem_plus {P Q : RegularExpression ℕ} {w : List ℕ} :
    w ∈ (RegularExpression.plus P Q).matches' ↔ w ∈ P.matches' ∨ w ∈ Q.matches' := by
  rw [matches'_plus, Language.mem_add]

theorem mem_comp {P Q : RegularExpression ℕ} {w : List ℕ} :
    w ∈ (RegularExpression.comp P Q).matches' ↔
      ∃ a ∈ P.matches', ∃ b ∈ Q.matches', a ++ b = w := by
  rw [matches'_comp, Language.mem_mul]

theorem mem_star {P : RegularExpression ℕ} {w : List ℕ} :
    w ∈ (RegularExpression.star P).matches' ↔
      ∃ L : List (List ℕ), w = L.flatten ∧ ∀ y ∈ L, y ∈ P.matches' := by
  rw [matches'_star, Language.mem_kstar]

theorem mem_char {a : ℕ} {w : List ℕ} : w ∈ (RegularExpression.char a).matches' ↔ w = [a] := by
  rw [matches'_char]; rfl

theorem mem_epsilon {w : List ℕ} : w ∈ (RegularExpression.epsilon : RegularExpression ℕ).matches' ↔
    w = [] := by
  rw [matches'_epsilon']; exact Language.mem_one w

theorem not_mem_zero {w : List ℕ} : w ∉ (RegularExpression.zero : RegularExpression ℕ).matches' := by
  rw [matches'_zero']; exact Language.notMem_zero w

theorem mem_sumRE {rs : List (RegularExpression ℕ)} {w : List ℕ} :
    w ∈ (sumRE rs).matches' ↔ ∃ r ∈ rs, w ∈ r.matches' := by
  induction rs with
  | nil => simp only [sumRE, List.not_mem_nil, false_and, exists_false, iff_false]; exact not_mem_zero
  | cons r rs ih => simp only [sumRE, mem_plus, ih, List.mem_cons, exists_eq_or_imp]

theorem mem_charsRE {S : List ℕ} {w : List ℕ} : w ∈ (charsRE S).matches' ↔ ∃ a ∈ S, w = [a] := by
  simp only [charsRE, mem_sumRE, List.mem_map, exists_exists_and_eq_and, mem_char]

theorem mem_catRE_chars (Ss : List (List ℕ)) (w : List ℕ) :
    w ∈ (catRE (Ss.map charsRE)).matches' ↔ List.Forall₂ (fun a S => a ∈ S) w Ss := by
  induction Ss generalizing w with
  | nil => simp only [List.map_nil, catRE, mem_epsilon, List.forall₂_nil_right_iff]
  | cons S Ss ih =>
    simp only [List.map_cons, catRE, mem_comp, mem_charsRE, ih, List.forall₂_cons_right_iff]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
      exact ⟨a, b, ha, hb, rfl⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨[a], ⟨a, ha, rfl⟩, b, hb, rfl⟩

/-- A word satisfies a pattern of length `L`. -/
def PMatch (L : ℕ) (sp : ℕ → List ℕ) (w : List ℕ) : Prop :=
  w.length = L ∧ ∀ p < L, w.getD p 0 ∈ sp p

theorem mem_patRE {L : ℕ} {sp : ℕ → List ℕ} {w : List ℕ} :
    w ∈ (patRE L sp).matches' ↔ PMatch L sp w := by
  rw [patRE, show ((List.range L).map fun p => charsRE (sp p)) = ((List.range L).map sp).map charsRE
    by rw [List.map_map]; rfl, mem_catRE_chars, List.forall₂_iff_get]
  simp only [List.length_map, List.length_range, List.get_eq_getElem, List.getElem_map,
    List.getElem_range, PMatch]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun p hp => ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h p (by omega) hp
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun p h1 h2 => ?_⟩
    have := h p h2
    rwa [List.getD_eq_getElem _ _ h1] at this

/-! ### Letters -/

theorem mem_regLetters_of_mem : ∀ (r : RegularExpression ℕ) (w : List ℕ),
    w ∈ r.matches' → ∀ a ∈ w, a ∈ Problem.regLetters r
  | .zero, w, hw, _, _ => absurd hw not_mem_zero
  | .epsilon, w, hw, a, ha => by
    rw [mem_epsilon] at hw; subst hw; simp at ha
  | .char b, w, hw, a, ha => by
    rw [mem_char] at hw; subst hw; simpa [Problem.regLetters] using ha
  | .plus P Q, w, hw, a, ha => by
    rw [mem_plus] at hw
    simp only [Problem.regLetters, List.mem_append]
    rcases hw with hw | hw
    · exact Or.inl (mem_regLetters_of_mem P w hw a ha)
    · exact Or.inr (mem_regLetters_of_mem Q w hw a ha)
  | .comp P Q, w, hw, a, ha => by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_comp.1 hw
    simp only [Problem.regLetters, List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (mem_regLetters_of_mem P u hu a ha)
    · exact Or.inr (mem_regLetters_of_mem Q v hv a ha)
  | .star P, w, hw, a, ha => by
    obtain ⟨L, rfl, hL⟩ := mem_star.1 hw
    obtain ⟨y, hy, hay⟩ := List.mem_flatten.1 ha
    exact mem_regLetters_of_mem P y (hL y hy) a hay

theorem regLetters_sumRE {rs : List (RegularExpression ℕ)} {B : ℕ}
    (h : ∀ r ∈ rs, ∀ a ∈ Problem.regLetters r, a < B) :
    ∀ a ∈ Problem.regLetters (sumRE rs), a < B := by
  induction rs with
  | nil => simp [sumRE, Problem.regLetters]
  | cons r rs ih =>
    intro a ha
    simp only [sumRE, Problem.regLetters, List.mem_append] at ha
    rcases ha with ha | ha
    · exact h r (by simp) a ha
    · exact ih (fun r' hr' => h r' (by simp [hr'])) a ha

theorem regLetters_catRE {rs : List (RegularExpression ℕ)} {B : ℕ}
    (h : ∀ r ∈ rs, ∀ a ∈ Problem.regLetters r, a < B) :
    ∀ a ∈ Problem.regLetters (catRE rs), a < B := by
  induction rs with
  | nil => simp [catRE, Problem.regLetters]
  | cons r rs ih =>
    intro a ha
    simp only [catRE, Problem.regLetters, List.mem_append] at ha
    rcases ha with ha | ha
    · exact h r (by simp) a ha
    · exact ih (fun r' hr' => h r' (by simp [hr'])) a ha

theorem regLetters_charsRE {S : List ℕ} {B : ℕ} (h : ∀ a ∈ S, a < B) :
    ∀ a ∈ Problem.regLetters (charsRE S), a < B := by
  apply regLetters_sumRE
  intro r hr a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
  simp only [Problem.regLetters, List.mem_singleton] at ha
  subst ha; exact h _ hb

theorem regLetters_patRE {L : ℕ} {sp : ℕ → List ℕ} {B : ℕ} (h : ∀ p < L, ∀ a ∈ sp p, a < B) :
    ∀ a ∈ Problem.regLetters (patRE L sp), a < B := by
  apply regLetters_catRE
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  exact regLetters_charsRE (h p (List.mem_range.1 hp))

end CRPQMin
