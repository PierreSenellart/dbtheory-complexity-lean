import Problem

/-!
# Basic notions: walks with endpoints, infix-freeness, symbolic words
-/

namespace Res

open Problem

/-- A fact `(tail, label, head)`. -/
abbrev Fact : Type := ℕ × ℕ × ℕ

/-- A walk from `u` to `v` along facts of `F`, labeled by a word. -/
def Walk (F : Finset Fact) : ℕ → List ℕ → ℕ → Prop
  | u, [], v => u = v
  | u, a :: w, v => ∃ y, (u, a, y) ∈ F ∧ Walk F y w v

theorem walk_nil {F : Finset Fact} {u v : ℕ} : Walk F u [] v ↔ u = v := Iff.rfl

theorem walk_cons {F : Finset Fact} {u v a : ℕ} {w : List ℕ} :
    Walk F u (a :: w) v ↔ ∃ y, (u, a, y) ∈ F ∧ Walk F y w v := Iff.rfl

theorem walk_append {F : Finset Fact} :
    ∀ {u v x : ℕ} {w₁ w₂ : List ℕ}, Walk F u w₁ v → Walk F v w₂ x → Walk F u (w₁ ++ w₂) x
  | _, _, _, [], _, h₁, h₂ => by
    simp only [Walk] at h₁
    subst h₁
    simpa using h₂
  | _, _, _, a :: w₁, _, ⟨y, hy, h₁⟩, h₂ => ⟨y, hy, walk_append h₁ h₂⟩

theorem walk_append_iff {F : Finset Fact} :
    ∀ {u x : ℕ} {w₁ w₂ : List ℕ}, Walk F u (w₁ ++ w₂) x ↔ ∃ v, Walk F u w₁ v ∧ Walk F v w₂ x
  | _, _, [], _ => by simp [Walk]
  | u, x, a :: w₁, w₂ => by
    simp only [List.cons_append, Walk]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨v, h₁, h₂⟩ := (walk_append_iff (u := y)).mp h
      exact ⟨v, ⟨y, hy, h₁⟩, h₂⟩
    · rintro ⟨v, ⟨y, hy, h₁⟩, h₂⟩
      exact ⟨y, hy, walk_append h₁ h₂⟩

theorem walk_mono {F G : Finset Fact} (hFG : F ⊆ G) :
    ∀ {u v : ℕ} {w : List ℕ}, Walk F u w v → Walk G u w v
  | _, _, [], h => h
  | _, _, _ :: _, ⟨y, hy, h⟩ => ⟨y, hFG hy, walk_mono hFG h⟩

theorem walkFrom_iff {F : Finset Fact} :
    ∀ {u : ℕ} {w : List ℕ}, WalkFrom F u w ↔ ∃ v, Walk F u w v
  | u, [] => by simp [WalkFrom, Walk]
  | u, a :: w => by
    simp only [WalkFrom, Walk]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨v, hv⟩ := (walkFrom_iff (u := y)).mp h
      exact ⟨v, y, hy, hv⟩
    · rintro ⟨v, y, hy, hv⟩
      exact ⟨y, hy, (walkFrom_iff (u := y)).mpr ⟨v, hv⟩⟩

theorem walkFrom_mono {F G : Finset Fact} (hFG : F ⊆ G) {u : ℕ} {w : List ℕ}
    (h : WalkFrom F u w) : WalkFrom G u w := by
  obtain ⟨v, hv⟩ := walkFrom_iff.mp h
  exact walkFrom_iff.mpr ⟨v, walk_mono hFG hv⟩

/-- A walk labeled by `p ++ w ++ s` contains a walk labeled by `w`. -/
theorem walkFrom_infix {F : Finset Fact} {u : ℕ} {w w' : List ℕ} (hw : w <:+: w')
    (h : WalkFrom F u w') : ∃ u', WalkFrom F u' w := by
  obtain ⟨p, s, rfl⟩ := hw
  obtain ⟨v, hv⟩ := walkFrom_iff.mp h
  obtain ⟨x, hx, -⟩ := walk_append_iff.mp hv
  obtain ⟨y, -, hy⟩ := walk_append_iff.mp hx
  exact ⟨y, walkFrom_iff.mpr ⟨x, hy⟩⟩

theorem satisfies_mono {F G : Finset Fact} (hFG : F ⊆ G) {Lg : Finset (List ℕ)}
    (h : Satisfies F Lg) : Satisfies G Lg := by
  obtain ⟨w, hw, u, hu⟩ := h
  exact ⟨w, hw, u, walkFrom_mono hFG hu⟩

/-! ### Infix-freeness -/

/-- No infix of `w` is in the language. -/
def NoInfix (Lg : Finset (List ℕ)) (w : List ℕ) : Prop :=
  ∀ u, u <:+: w → u ∉ Lg

theorem NoInfix.mono {Lg : Finset (List ℕ)} {w w' : List ℕ} (h : NoInfix Lg w')
    (hw : w <:+: w') : NoInfix Lg w :=
  fun u hu => h u (hu.trans hw)

/-- In a reduced language, a word strictly shorter than one of its words, and an infix
of it, is not in the language. -/
theorem not_mem_of_infix_of_lt {Lg : Finset (List ℕ)} (hred : IsReduced Lg) {u l : List ℕ}
    (hl : l ∈ Lg) (hu : u <:+: l) (hlt : u.length < l.length) : u ∉ Lg := by
  intro huL
  obtain ⟨p, s, rfl⟩ := hu
  refine hred _ hl u huL ⟨p, s, rfl, ?_⟩
  intro h
  rw [List.append_eq_nil_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  simp at hlt

/-- An infix of a word of a reduced language, with a nonempty part cut away, has no
infix in the language. -/
theorem noInfix_of_strict {Lg : Finset (List ℕ)} (hred : IsReduced Lg) {l p w s : List ℕ}
    (hl : l ∈ Lg) (hlw : l = p ++ w ++ s) (hne : p ++ s ≠ []) : NoInfix Lg w := by
  intro u hu
  refine not_mem_of_infix_of_lt hred hl (hu.trans ⟨p, s, hlw.symm⟩) ?_
  have h1 := hu.length_le
  have h2 : 0 < (p ++ s).length := List.length_pos_iff.mpr hne
  rw [hlw]
  simp only [List.length_append] at h2 ⊢
  omega

theorem nil_not_mem {Lg : Finset (List ℕ)} (hred : IsReduced Lg) {l : List ℕ} (hl : l ∈ Lg)
    (hne : l ≠ []) : ([] : List ℕ) ∉ Lg :=
  not_mem_of_infix_of_lt hred hl List.nil_infix (List.length_pos_iff.mpr hne)

/-! ### Symbolic words -/

/-- Evaluation of a symbolic word: each symbol stands for a word. -/
def ev (ρ : ℕ → List ℕ) (S : List ℕ) : List ℕ := S.flatMap ρ

@[simp] theorem ev_nil (ρ : ℕ → List ℕ) : ev ρ [] = [] := rfl

@[simp] theorem ev_cons (ρ : ℕ → List ℕ) (s : ℕ) (S : List ℕ) :
    ev ρ (s :: S) = ρ s ++ ev ρ S := by simp [ev]

@[simp] theorem ev_append (ρ : ℕ → List ℕ) (S T : List ℕ) :
    ev ρ (S ++ T) = ev ρ S ++ ev ρ T := by simp [ev]

theorem ev_infix (ρ : ℕ → List ℕ) {S T : List ℕ} (h : S <:+: T) : ev ρ S <:+: ev ρ T := by
  obtain ⟨p, s, rfl⟩ := h
  exact ⟨ev ρ p, ev ρ s, by simp⟩

end Res
