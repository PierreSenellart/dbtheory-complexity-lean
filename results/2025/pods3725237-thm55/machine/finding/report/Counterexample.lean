import Problem

/-!
# A counterexample to the reduction of Lemma 6.3 + Lemma E.17 on CRPQ(SRE) with alternation

Letters: `a = 0`, `b = 1`, `c = 2`, `▽x = 3`, `▽y = 4`. Variables: `x = 0`, `y = 1`, `u = 2`,
`v = 3`.

* `γ₁() = x —(a+b)→ y ∧ x —(a+c)→ y` and `γ₂() = u —b→ v` (Boolean CRPQ(SRE)s).
* `γ₁ ⊈ γ₂` (`not_contained`): the database with the single edge `0 —a→ 1`.
* The reduction of Lemma 6.3 with the canonization of Lemma E.17 outputs the instance
  `⟨δ₁ ∧ γ₂, ‖δ₁‖_at = 4⟩` with `δ₁ = γ₁ ∧ x —▽x→ x ∧ y —▽y→ y` (no atom of `γ₁` is locally
  redundant, and its atoms cannot be refined into `a`/`a⁺` atoms). This is a yes-instance
  (`reduced_isYes`), although `γ₁ ⊈ γ₂`.
-/

open Problem

namespace Counterexample

theorem pathLabel_single {N : ℕ} (E : Fin N → ℕ → Fin N → Prop) (u v : Fin N) (a : ℕ) :
    PathLabel E u [a] v ↔ E u a v := by
  simp [PathLabel]

theorem sre_alt_lang (as : List ℕ) : SRE.lang [SREFactor.alt as] = {w | ∃ a ∈ as, w = [a]} := by
  simp only [SRE.lang, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem ex_alt {N : ℕ} (E : Fin N → ℕ → Fin N → Prop) (u v : Fin N) (as : List ℕ) :
    (∃ w ∈ SRE.lang [SREFactor.alt as], PathLabel E u w v) ↔ ∃ a ∈ as, E u a v := by
  rw [sre_alt_lang]
  constructor
  · rintro ⟨w, ⟨a, ha, rfl⟩, hp⟩
    exact ⟨a, ha, (pathLabel_single E u v a).1 hp⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨[a], ⟨a, ha, rfl⟩, (pathLabel_single E u v a).2 he⟩

theorem ex_char {N : ℕ} (E : Fin N → ℕ → Fin N → Prop) (u v : Fin N) (a : ℕ) :
    (∃ w ∈ (RegularExpression.char a).matches', PathLabel E u w v) ↔ E u a v := by
  rw [RegularExpression.matches'_char]
  constructor
  · rintro ⟨w, hw, hp⟩
    rw [Set.mem_singleton_iff.1 hw] at hp
    exact (pathLabel_single E u v a).1 hp
  · intro he
    exact ⟨[a], rfl, (pathLabel_single E u v a).2 he⟩

/-- Satisfaction of a Boolean CRPQ with at least one atom, through a total assignment. -/
theorem satisfies_iff {L : Type} (lang : L → Language ℕ) (t0 : ℕ × L × ℕ)
    (atoms : List (ℕ × L × ℕ)) {N : ℕ} (E : Fin N → ℕ → Fin N → Prop) (u : List (Fin N)) :
    (⟨[], t0 :: atoms⟩ : CRPQ L).Satisfies lang E u ↔
      u = [] ∧ ∃ g : ℕ → Fin N, ∀ t ∈ t0 :: atoms,
        ∃ w ∈ lang t.2.1, PathLabel E (g t.1) w (g t.2.2) := by
  constructor
  · rintro ⟨f, hu, h⟩
    refine ⟨by simpa using hu, ?_⟩
    let d : Fin N := f ⟨t0.1, Or.inr ⟨t0, by simp, Or.inl rfl⟩⟩
    classical
    refine ⟨fun x => if hx : (⟨[], t0 :: atoms⟩ : CRPQ L).IsVar x then f ⟨x, hx⟩ else d, ?_⟩
    intro t ht
    obtain ⟨w, hw, hp⟩ := h ⟨t, ht⟩ (List.mem_attach _ _)
    refine ⟨w, hw, ?_⟩
    have h1 : (⟨[], t0 :: atoms⟩ : CRPQ L).IsVar t.1 := Or.inr ⟨t, ht, Or.inl rfl⟩
    have h2 : (⟨[], t0 :: atoms⟩ : CRPQ L).IsVar t.2.2 := Or.inr ⟨t, ht, Or.inr rfl⟩
    simp only [h1, h2, dite_true]
    exact hp
  · rintro ⟨hu, g, h⟩
    refine ⟨fun x => g x.1, by simp [hu], ?_⟩
    intro t _
    exact h t.1 t.2

def A : Finset ℕ := {0, 1, 2, 3, 4}

/-- `δ₁ ∧ γ₂`. -/
def reducedQuery : UCRPQ SRE :=
  ⟨0, [⟨[], [(0, [.alt [3]], 0), (1, [.alt [4]], 1), (0, [.alt [0, 1]], 1),
    (0, [.alt [0, 2]], 1), (2, [.alt [1]], 3)]⟩]⟩

open RegularExpression in
/-- An equivalent union of CRPQs with 4 atoms each. -/
def smallQuery : UCRPQ (RegularExpression ℕ) :=
  ⟨0, [⟨[], [(0, char 3, 0), (1, char 4, 1), (0, char 0, 1), (2, char 1, 3)]⟩,
       ⟨[], [(0, char 3, 0), (1, char 4, 1), (0, char 1, 1), (0, char 0, 1)]⟩,
       ⟨[], [(0, char 3, 0), (1, char 4, 1), (0, char 1, 1), (0, char 2, 1)]⟩]⟩

theorem reduced_isYes : IsYes ⟨A, reducedQuery, 4⟩ := by
  refine ⟨?_, smallQuery, rfl, ?_, ?_, ?_⟩
  · intro γ hγ
    simp only [reducedQuery, List.mem_singleton] at hγ
    subst hγ
    refine ⟨rfl, ?_⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [SRE.IsOver, A]
  · intro γ hγ
    simp only [smallQuery, List.mem_cons, List.not_mem_nil, or_false] at hγ
    refine ⟨by rcases hγ with rfl | rfl | rfl <;> rfl, ?_⟩
    intro t ht
    rcases hγ with rfl | rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [reIsOver, A]
  · simp [smallQuery]
  · intro N E _ u
    simp only [UCRPQ.Satisfies, reducedQuery, smallQuery, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left]
    rw [satisfies_iff, satisfies_iff, satisfies_iff, satisfies_iff]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true, ex_alt, ex_char,
      false_implies, implies_true]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      false_implies, implies_true, and_true, IsEmpty.forall_iff, forall_const]
    try rw [← and_or_left, ← and_or_left]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨g, h3, h4, hab, hac, hb⟩
      rcases hab with ha | hb' <;> rcases hac with ha' | hc
      · exact Or.inl ⟨g, h3, h4, ha, hb⟩
      · exact Or.inl ⟨g, h3, h4, ha, hb⟩
      · exact Or.inr (Or.inl ⟨g, h3, h4, hb', ha'⟩)
      · exact Or.inr (Or.inr ⟨g, h3, h4, hb', hc⟩)
    · rintro (h | h | h)
      · obtain ⟨g, h3, h4, ha, hb⟩ := h
        exact ⟨g, h3, h4, Or.inl ha, Or.inl ha, hb⟩
      · obtain ⟨g, h3, h4, hb, ha⟩ := h
        exact ⟨fun n => g (n % 2), h3, h4, Or.inr hb, Or.inl ha, hb⟩
      · obtain ⟨g, h3, h4, hb, hc⟩ := h
        exact ⟨fun n => g (n % 2), h3, h4, Or.inr hb, Or.inr hc, hb⟩

/-- `γ₁ = x —(a+b)→ y ∧ x —(a+c)→ y`. -/
def γ₁ : CRPQ SRE := ⟨[], [(0, [.alt [0, 1]], 1), (0, [.alt [0, 2]], 1)]⟩

/-- `γ₂ = u —b→ v`. -/
def γ₂ : CRPQ SRE := ⟨[], [(2, [.alt [1]], 3)]⟩

/-- `γ₁ ⊈ γ₂`: on the database with the single edge `0 —a→ 1`. -/
theorem not_contained :
    ∃ (N : ℕ) (E : Fin N → ℕ → Fin N → Prop), IsGraphOver A E ∧
      γ₁.Satisfies SRE.lang E [] ∧ ¬ γ₂.Satisfies SRE.lang E [] := by
  refine ⟨2, fun p a q => p = 0 ∧ a = 0 ∧ q = 1, ?_, ?_, ?_⟩
  · rintro p a q ⟨-, rfl, -⟩; simp [A]
  · rw [γ₁, satisfies_iff]
    refine ⟨rfl, fun n => if n = 0 then 0 else 1, ?_⟩
    simp [ex_alt]
  · rw [γ₂, satisfies_iff]
    simp [ex_alt]

end Counterexample

#print axioms Counterexample.reduced_isYes
#print axioms Counterexample.not_contained
