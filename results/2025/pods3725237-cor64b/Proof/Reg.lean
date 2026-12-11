import Mathlib

/-!
# Regular expressions built by folds, and their languages
-/

namespace Reg

abbrev RE := RegularExpression ℕ

/-- `op (body p₁) (op (body p₂) (… last))`. -/
def pfold {α : Type} (op : RE → RE → RE) (ps : List α) (body : α → RE) (last : RE) : RE :=
  ps.foldr (fun p acc => op (body p) acc) last

@[simp] theorem pfold_nil {α : Type} (op : RE → RE → RE) (body : α → RE) (last : RE) :
    pfold op [] body last = last := rfl

@[simp] theorem pfold_cons {α : Type} (op : RE → RE → RE) (p : α) (ps : List α) (body : α → RE)
    (last : RE) : pfold op (p :: ps) body last = op (body p) (pfold op ps body last) := rfl

/-- A one-letter choice. -/
def item (a b : ℕ) : RE := .plus (.char a) (.char b)

/-- The letters `8, …, 12`. -/
def sigma : RE := .plus (.char 8) (.plus (.char 9) (.plus (.char 10) (.plus (.char 11) (.char 12))))

def sigStar : RE := .star sigma

theorem mem_char {a : ℕ} {u : List ℕ} : u ∈ (RegularExpression.char a).matches' ↔ u = [a] :=
  Iff.rfl

theorem mem_plus {P Q : RE} {u : List ℕ} :
    u ∈ (RegularExpression.plus P Q).matches' ↔ u ∈ P.matches' ∨ u ∈ Q.matches' :=
  Iff.rfl

theorem mem_comp {P Q : RE} {u : List ℕ} :
    u ∈ (RegularExpression.comp P Q).matches' ↔ ∃ x ∈ P.matches', ∃ y ∈ Q.matches', u = x ++ y := by
  simp only [RegularExpression.matches', Language.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩

theorem mem_star {P : RE} {u : List ℕ} :
    u ∈ (RegularExpression.star P).matches' ↔ ∃ S : List (List ℕ), u = S.flatten ∧ ∀ y ∈ S, y ∈ P.matches' := by
  simp only [RegularExpression.matches', Language.mem_kstar]

theorem mem_zero {u : List ℕ} : u ∉ (RegularExpression.zero : RE).matches' := fun h => h

theorem mem_eps {u : List ℕ} : u ∈ (RegularExpression.epsilon : RE).matches' ↔ u = [] := Iff.rfl

theorem mem_item {a b : ℕ} {u : List ℕ} : u ∈ (item a b).matches' ↔ u = [a] ∨ u = [b] := Iff.rfl

theorem mem_sigma {u : List ℕ} : u ∈ sigma.matches' ↔ ∃ x, u = [x] ∧ 8 ≤ x ∧ x ≤ 12 := by
  simp only [sigma, mem_plus, mem_char]
  constructor
  · rintro (h | h | h | h | h) <;> exact ⟨_, h, by omega, by omega⟩
  · rintro ⟨x, rfl, h1, h2⟩
    interval_cases x <;> simp

theorem flatten_map_single (u : List ℕ) : u = (u.map fun x => [x]).flatten := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append]; rw [← ih]

theorem mem_sigStar {u : List ℕ} : u ∈ sigStar.matches' ↔ ∀ x ∈ u, 8 ≤ x ∧ x ≤ 12 := by
  rw [sigStar, mem_star]
  constructor
  · rintro ⟨S, rfl, hS⟩ x hx
    obtain ⟨y, hy, hxy⟩ := List.mem_flatten.mp hx
    obtain ⟨z, rfl, h1, h2⟩ := mem_sigma.mp (hS y hy)
    rw [List.mem_singleton] at hxy; subst hxy; exact ⟨h1, h2⟩
  · intro h
    refine ⟨u.map (fun x => [x]), flatten_map_single u, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact mem_sigma.mpr ⟨x, rfl, h x hx⟩

theorem mem_pfold_plus_zero {α : Type} {ps : List α} {body : α → RE} {u : List ℕ} :
    u ∈ (pfold .plus ps body .zero).matches' ↔ ∃ p ∈ ps, u ∈ (body p).matches' := by
  induction ps with
  | nil => simp only [pfold_nil, List.not_mem_nil, false_and, exists_false, iff_false]; exact mem_zero
  | cons p ps ih =>
    rw [pfold_cons, mem_plus, ih]
    simp

theorem mem_pfold_items {α : Type} {ps : List α} {a b : α → ℕ} {last : RE} {u : List ℕ} :
    u ∈ (pfold .comp ps (fun p => item (a p) (b p)) last).matches' ↔
      ∃ l, List.Forall₂ (fun p c => c = a p ∨ c = b p) ps l ∧ ∃ u' ∈ last.matches', u = l ++ u' := by
  induction ps generalizing u with
  | nil =>
    simp only [pfold_nil, List.forall₂_nil_left_iff]
    constructor
    · intro h; exact ⟨[], rfl, u, h, rfl⟩
    · rintro ⟨l, rfl, u', hu', rfl⟩; simpa using hu'
  | cons p ps ih =>
    rw [pfold_cons, mem_comp]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨l, hl, u', hu', rfl⟩ := ih.mp hy
      rcases mem_item.mp hx with rfl | rfl
      · exact ⟨a p :: l, List.Forall₂.cons (Or.inl rfl) hl, u', hu', rfl⟩
      · exact ⟨b p :: l, List.Forall₂.cons (Or.inr rfl) hl, u', hu', rfl⟩
    · rintro ⟨l, hl, u', hu', rfl⟩
      cases hl with
      | cons hc hl' =>
        rename_i c l'
        exact ⟨[c], mem_item.mpr (by rcases hc with h | h <;> simp [h]), l' ++ u',
          ih.mpr ⟨l', hl', u', hu', rfl⟩, rfl⟩

end Reg
