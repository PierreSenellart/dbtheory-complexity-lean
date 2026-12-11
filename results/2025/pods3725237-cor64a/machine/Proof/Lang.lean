import Proof.Regex

/-!
# Regular-expression combinators and their languages
-/

namespace ProofLang

open ProofRegex RegularExpression

/-- Union of a list of regular expressions. -/
def alt : List RE → RE
  | [] => zero
  | r :: rs => plus r (alt rs)

/-- Concatenation of a list of regular expressions. -/
def cat : List RE → RE
  | [] => epsilon
  | r :: rs => comp r (cat rs)

/-- A single letter from a list of letters. -/
def cls (S : List ℕ) : RE := alt (S.map char)

@[simp] theorem mem_alt (rs : List RE) (w : List ℕ) :
    w ∈ (alt rs).matches' ↔ ∃ r ∈ rs, w ∈ r.matches' := by
  induction rs with
  | nil => simp [alt]
  | cons r rs ih => simp only [alt, mem_plus, ih, List.mem_cons, exists_eq_or_imp]

@[simp] theorem mem_cat_nil (w : List ℕ) : w ∈ (cat []).matches' ↔ w = [] := by
  simp [cat]

@[simp] theorem mem_cat_cons (r : RE) (rs : List RE) (w : List ℕ) :
    w ∈ (cat (r :: rs)).matches' ↔ ∃ a ∈ r.matches', ∃ b ∈ (cat rs).matches', a ++ b = w :=
  mem_comp _ _ _

@[simp] theorem mem_cls (S : List ℕ) (w : List ℕ) : w ∈ (cls S).matches' ↔ ∃ a ∈ S, w = [a] := by
  rw [cls, mem_alt]
  constructor
  · rintro ⟨r, hr, hw⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    exact ⟨a, ha, (mem_char _ _).1 hw⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨char a, List.mem_map.2 ⟨a, ha, rfl⟩, (mem_char _ _).2 rfl⟩

theorem mem_cat_append (rs ss : List RE) (w : List ℕ) :
    w ∈ (cat (rs ++ ss)).matches' ↔
      ∃ a ∈ (cat rs).matches', ∃ b ∈ (cat ss).matches', a ++ b = w := by
  induction rs generalizing w with
  | nil => simp
  | cons r rs ih =>
    simp only [List.cons_append, mem_cat_cons, ih]
    constructor
    · rintro ⟨a, ha, b, ⟨c, hc, d, hd, rfl⟩, rfl⟩
      exact ⟨a ++ c, ⟨a, ha, c, hc, rfl⟩, d, hd, by simp⟩
    · rintro ⟨x, ⟨a, ha, c, hc, rfl⟩, d, hd, rfl⟩
      exact ⟨a, ha, c ++ d, ⟨c, hc, d, hd, rfl⟩, by simp⟩

/-- A concatenation of single-letter classes matches exactly the words of the right length
whose letters are in the classes. -/
theorem mem_cat_cls (Ss : List (List ℕ)) (w : List ℕ) :
    w ∈ (cat (Ss.map cls)).matches' ↔
      w.length = Ss.length ∧ ∀ i (hi : i < w.length) (hj : i < Ss.length), w[i] ∈ Ss[i] := by
  induction Ss generalizing w with
  | nil => simp [List.length_eq_zero_iff]
  | cons S Ss ih =>
    simp only [List.map_cons, mem_cat_cons, mem_cls, ih]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, ⟨hb1, hb2⟩, rfl⟩
      refine ⟨by simp [hb1], ?_⟩
      intro i hi hj
      cases i with
      | zero => simpa using ha
      | succ i => simpa using hb2 i (by simp at hi; omega) (by simp at hj; omega)
    · rintro ⟨hl, h⟩
      cases w with
      | nil => simp at hl
      | cons a w =>
        have h0 := h 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        refine ⟨[a], ⟨a, h0, rfl⟩, w, ⟨by simpa using hl, ?_⟩, rfl⟩
        intro i hi hj
        have h1 := h (i + 1) (by simp; omega) (by simp; omega)
        simpa only [List.getElem_cons_succ] using h1

theorem mem_star_iff (r : RE) (w : List ℕ) :
    w ∈ (star r).matches' ↔ ∃ L : List (List ℕ), w = L.flatten ∧ ∀ y ∈ L, y ∈ r.matches' :=
  mem_star r w

/-! ### Over-alphabet lemmas -/

theorem over_alt {A : Finset ℕ} : ∀ {rs : List RE}, (∀ r ∈ rs, Problem.RegexOver A r) →
    Problem.RegexOver A (alt rs)
  | [], _ => trivial
  | r :: rs, h => ⟨h r (by simp), over_alt (fun s hs => h s (by simp [hs]))⟩

theorem over_cat {A : Finset ℕ} : ∀ {rs : List RE}, (∀ r ∈ rs, Problem.RegexOver A r) →
    Problem.RegexOver A (cat rs)
  | [], _ => trivial
  | r :: rs, h => ⟨h r (by simp), over_cat (fun s hs => h s (by simp [hs]))⟩

theorem over_cls {A : Finset ℕ} {S : List ℕ} (h : ∀ a ∈ S, a ∈ A) :
    Problem.RegexOver A (cls S) :=
  over_alt (by intro r hr; simp only [List.mem_map] at hr; obtain ⟨a, ha, rfl⟩ := hr; exact h a ha)

end ProofLang
