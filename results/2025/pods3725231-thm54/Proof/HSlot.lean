import Proof.HSem

/-!
# Hardness: slots, positions, head moves
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

variable {A : Type} [Language.turing.Structure A] [LinearOrder A]

theorem isMinA_iff [Fintype A] [Nonempty A] (a : A) :
    IsMinA a ↔ a = Finset.univ.min' Finset.univ_nonempty := by
  constructor
  · intro ha
    exact le_antisymm (ha _) (Finset.min'_le _ _ (Finset.mem_univ _))
  · rintro rfl b
    exact Finset.min'_le _ _ (Finset.mem_univ _)

theorem isMinA_unique {a b : A} (ha : IsMinA a) (hb : IsMinA b) : a = b :=
  le_antisymm (ha b) (hb a)

theorem exists_isMinA [Fintype A] [Nonempty A] : ∃ a : A, IsMinA a :=
  ⟨_, (isMinA_iff _).mpr rfl⟩

/-- The least element. -/
noncomputable def amin (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  Finset.univ.min' Finset.univ_nonempty

theorem isMinA_amin [Fintype A] [Nonempty A] : IsMinA (amin A) :=
  (isMinA_iff _).mpr rfl

theorem allMin_iff [Fintype A] [Nonempty A] (x : Fin 5 → A) :
    AllMin x ↔ x = fun _ => amin A := by
  constructor
  · intro hx; funext i; exact isMinA_unique (hx i) isMinA_amin
  · rintro rfl i; exact isMinA_amin

theorem slLt_irrefl (p a : A) : ¬ SlLt p a p a := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

theorem slLt_trans {p a p' a' p'' a'' : A} (h1 : SlLt p a p' a') (h2 : SlLt p' a' p'' a'') :
    SlLt p a p'' a'' := by
  rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr ⟨rfl, h1.trans h2⟩

theorem slLt_total (p a p' a' : A) : SlLt p a p' a' ∨ (p = p' ∧ a = a') ∨ SlLt p' a' p a := by
  rcases lt_trichotomy p p' with h | rfl | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a a' with h' | rfl | h'
    · exact Or.inl (Or.inr ⟨rfl, h'⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h'⟩))
  · exact Or.inr (Or.inr (Or.inl h))

section Fin

variable [Fintype A]

open Classical in
/-- The slots, as a finite set. -/
noncomputable def slots (A : Type) [Language.turing.Structure A] [Fintype A] : Finset (A × A) :=
  Finset.univ.filter fun s => TMPosn s.1

/-- A slot-lexicographic key. -/
def sKey (s : A × A) : Lex (A × A) := toLex s

theorem slLt_iff (p a p' a' : A) : SlLt p a p' a' ↔ sKey (p, a) < sKey (p', a') := by
  simp only [SlLt, sKey, Prod.Lex.toLex_lt_toLex]

theorem exists_first (hp : ∃ p, TMPosn (A := A) p) : ∃ p a : A, FirstSlot p a := by
  classical
  have hne : (slots A).Nonempty := by
    obtain ⟨p, hp⟩ := hp; exact ⟨(p, p), by simp [slots, hp]⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (slots A) sKey hne
  refine ⟨s.1, s.2, (Finset.mem_filter.mp hs).2, fun p' a' hp' hlt => ?_⟩
  rw [slLt_iff] at hlt
  have := hmin (p', a') (by simp [slots, hp'])
  exact absurd hlt (not_lt.mpr this)

theorem exists_last (hp : ∃ p, TMPosn (A := A) p) : ∃ p a : A, LastSlot p a := by
  classical
  have hne : (slots A).Nonempty := by
    obtain ⟨p, hp⟩ := hp; exact ⟨(p, p), by simp [slots, hp]⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (slots A) sKey hne
  refine ⟨s.1, s.2, (Finset.mem_filter.mp hs).2, fun p' a' hp' hlt => ?_⟩
  rw [slLt_iff] at hlt
  have := hmax (p', a') (by simp [slots, hp'])
  exact absurd hlt (not_lt.mpr this)

theorem exists_next {p a : A} (hp : TMPosn p) (hl : ¬ LastSlot p a) :
    ∃ p' a', NextSlot p a p' a' := by
  classical
  simp only [LastSlot, hp, true_and, not_forall, not_not] at hl
  obtain ⟨p1, a1, hp1, hlt1⟩ := hl
  have hne : ((slots A).filter fun s => SlLt p a s.1 s.2).Nonempty :=
    ⟨(p1, a1), by simp [slots, hp1, hlt1]⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ sKey hne
  simp only [Finset.mem_filter, slots, Finset.mem_univ, true_and] at hs
  refine ⟨s.1, s.2, hp, hs.1, hs.2, fun p'' a'' hp'' ⟨h1, h2⟩ => ?_⟩
  have := hmin (p'', a'') (by simp [slots, hp'', h1])
  rw [slLt_iff] at h2
  exact absurd h2 (not_lt.mpr this)

end Fin

theorem first_unique {p a p' a' : A} (h : FirstSlot p a) (h' : FirstSlot p' a') :
    p = p' ∧ a = a' := by
  rcases slLt_total p a p' a' with hl | he | hl
  · exact absurd hl (h'.2 p a h.1)
  · exact he
  · exact absurd hl (h.2 p' a' h'.1)

theorem last_unique {p a p' a' : A} (h : LastSlot p a) (h' : LastSlot p' a') :
    p = p' ∧ a = a' := by
  rcases slLt_total p a p' a' with hl | he | hl
  · exact absurd hl (h.2 p' a' h'.1)
  · exact he
  · exact absurd hl (h'.2 p a h.1)

theorem next_unique {p a p' a' p'' a'' : A} (h : NextSlot p a p' a') (h' : NextSlot p a p'' a'') :
    p' = p'' ∧ a' = a'' := by
  rcases slLt_total p' a' p'' a'' with hl | he | hl
  · exact absurd ⟨h.2.2.1, hl⟩ (h'.2.2.2 p' a' h.2.1)
  · exact he
  · exact absurd ⟨h'.2.2.1, hl⟩ (h.2.2.2 p'' a'' h'.2.1)

theorem not_last_of_next {p a p' a' : A} (h : NextSlot p a p' a') : ¬ LastSlot p a :=
  fun hl => hl.2 p' a' h.2.1 h.2.2.1

/-! ### Positions of the machine -/

omit [LinearOrder A] in
theorem minPos_unique (hw : MWF A) {h h' : A} (h1 : MinPos TMLe TMPosn h)
    (h2 : MinPos TMLe TMPosn h') : h = h' :=
  hw.1.2.2.1 h h' (h1.2 h' h2.1) (h2.2 h h1.1)

omit [LinearOrder A] in
theorem exists_minPos' [Finite A] (hw : MWF A) : ∃ h : A, MinPos TMLe TMPosn h := by
  classical
  obtain ⟨hlin, ⟨p, hp⟩, -⟩ := hw
  have := Fintype.ofFinite A
  let f : A → ℕ := fun x => (Finset.univ.filter fun q : A => TMPosn q ∧ TMLe q x).card
  have hne : (Finset.univ.filter fun q : A => TMPosn q).Nonempty := ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ f hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hmin
  refine ⟨q, hq, fun r hr => ?_⟩
  rcases hlin.2.2.2 q r with h1 | h1
  · exact h1
  · by_cases hqr : r = q
    · rw [hqr]; exact hlin.1 q
    · exfalso
      have hlt : f r < f q := by
        apply Finset.card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1, hlin.2.1 x r q hx.2 h1⟩
        · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq, hlin.1 q⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact hqr (hlin.2.2.1 r q h1 this.2)
      exact absurd (hmin r hr) (not_le.mpr hlt)

omit [LinearOrder A] in
theorem succPos_unique (hw : MWF A) {p q q' : A} (h1 : SuccPos TMLe TMPosn p q)
    (h2 : SuccPos TMLe TMPosn p q') : q = q' := by
  obtain ⟨hlin, -⟩ := hw
  obtain ⟨hp, hq, hpq, hne, hb⟩ := h1
  obtain ⟨-, hq', hpq', hne', hb'⟩ := h2
  rcases hlin.2.2.2 q q' with hqq | hqq
  · rcases hb' q hq hpq hqq with e | e
    · exact absurd e.symm hne
    · exact e
  · rcases hb q' hq' hpq' hqq with e | e
    · exact absurd e.symm hne'
    · exact e.symm

omit [LinearOrder A] in
theorem succPos_unique' (hw : MWF A) {p p' q : A} (h1 : SuccPos TMLe TMPosn p q)
    (h2 : SuccPos TMLe TMPosn p' q) : p = p' := by
  obtain ⟨hlin, -⟩ := hw
  obtain ⟨hp, hq, hpq, hne, hb⟩ := h1
  obtain ⟨hp', -, hpq', hne', hb'⟩ := h2
  rcases hlin.2.2.2 p p' with hpp | hpp
  · rcases hb p' hp' hpp hpq' with e | e
    · exact e.symm
    · exact absurd e hne'
  · rcases hb' p hp hpp hpq with e | e
    · exact e
    · exact absurd e hne

omit [LinearOrder A] in
theorem move_unique (hw : MWF A) {τ h h' h'' : A} (h1 : Move τ h h') (h2 : Move τ h h'') :
    h' = h'' := by
  rcases h1 with ⟨hr, h1⟩ | ⟨hr, h1⟩ <;> rcases h2 with ⟨hr', h2⟩ | ⟨hr', h2⟩
  · exact succPos_unique hw h1 h2
  · exact absurd hr hr'
  · exact absurd hr' hr
  · exact succPos_unique' hw h1 h2

end Proof
