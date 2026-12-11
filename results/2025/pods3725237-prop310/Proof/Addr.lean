import Proof.Defs

/-!
# Addresses of the wide corridor

The columns of the wide corridor are the sets of digits, ordered as binary numbers
(`WMSetLe`), the least element of the instance's order being the most significant
digit. The successor of a column is its binary increment, which is what the automaton
E4 checks digit by digit: a digit flips when all digits above it are set.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.wtile.Structure A]

/-- A column: a set of digits. -/
def IsPos (s : A → Prop) : Prop := ∀ x, s x → WTDig x

/-- The carry into digit `a`: every digit above `a` is set. -/
def Carry (s : A → Prop) (a : A) : Prop := ∀ y, WTDig y → Pr a y → s y

/-- The binary increment, digit by digit. -/
def IncOf (s : A → Prop) : A → Prop := fun a => WTDig a ∧ ¬ (s a ↔ Carry s a)

/-- The full column: every digit set. -/
def Full (s : A → Prop) : Prop := ∀ a, WTDig a → s a

section Lin

variable [Finite A] (hlin : IsLinOrd (WTLe (A := A)))
include hlin

omit [Finite A] in
theorem pr_trich (x y : A) : Pr x y ∨ x = y ∨ Pr y x := by
  rcases hlin.2.2.2 x y with h | h
  · by_cases h' : WTLe y x
    · exact Or.inr (Or.inl (hlin.2.2.1 _ _ h h'))
    · exact Or.inl ⟨h, h'⟩
  · by_cases h' : WTLe x y
    · exact Or.inr (Or.inl (hlin.2.2.1 _ _ h' h))
    · exact Or.inr (Or.inr ⟨h, h'⟩)

omit hlin [Finite A] in
theorem pr_irrefl (x : A) : ¬ Pr x x := fun h => h.2 h.1

omit [Finite A] in
theorem pr_trans {x y z : A} (h1 : Pr x y) (h2 : Pr y z) : Pr x z :=
  ⟨hlin.2.1 _ _ _ h1.1 h2.1, fun h => h1.2 (hlin.2.1 _ _ _ h2.1 h)⟩

omit hlin [Finite A] in
theorem pr_asymm {x y : A} (h1 : Pr x y) (h2 : Pr y x) : False := h1.2 h2.1

omit [Finite A] in
theorem le_of_not_pr {x y : A} (h : ¬ Pr y x) : WTLe x y := by
  rcases pr_trich hlin x y with h' | rfl | h'
  · exact h'.1
  · exact hlin.1 x
  · exact absurd h' h

omit [Finite A] in
theorem pr_of_le_ne {x y : A} (h : WTLe x y) (hne : x ≠ y) : Pr x y :=
  ⟨h, fun h' => hne (hlin.2.2.1 _ _ h h')⟩

/-- The structure of an increment around its carry position. -/
theorem incOf_struct {s : A → Prop} (hs : IsPos s) {u : A} (hu : WTDig u ∧ ¬ s u)
    (hmax : ∀ y, WTDig y ∧ ¬ s y → WTLe y u) :
    (∀ y, Pr y u → (IncOf s y ↔ s y)) ∧ IncOf s u ∧ (∀ y, Pr u y → ¬ IncOf s y) := by
  refine ⟨fun y hy => ?_, ⟨hu.1, fun h => ?_⟩, fun y hy => ?_⟩
  · by_cases hd : WTDig y
    · have hc : ¬ Carry s y := fun hc => hu.2 (hc u hu.1 hy)
      simp only [IncOf, hd, true_and]
      tauto
    · exact iff_of_false (fun h => hd h.1) (fun h => hd (hs y h))
  · refine hu.2 (h.2 fun y hy hpr => ?_)
    by_contra hsy
    exact pr_asymm hpr (pr_of_le_ne hlin (hmax y ⟨hy, hsy⟩)
      (fun he => by subst he; exact pr_irrefl _ hpr) |> fun h => h) |>.elim
  · rintro ⟨hd, hne⟩
    have hsy : s y := by
      by_contra hsy
      exact hy.2 (hmax y ⟨hd, hsy⟩)
    have hcy : Carry s y := by
      intro z hz hpr
      by_contra hsz
      exact (pr_trans hlin hy hpr).2 (hmax z ⟨hz, hsz⟩)
    exact hne ⟨fun _ => hcy, fun _ => hsy⟩

omit hlin [Finite A] in
theorem incOf_isPos (s : A → Prop) : IsPos (IncOf s) := fun _ h => h.1

/-- The increment of a non-full column is above it. -/
theorem lt_incOf {s : A → Prop} (hs : IsPos s) (hf : ¬ Full s) :
    WMSetLe WTLe s (IncOf s) ∧ s ≠ IncOf s := by
  have hne : ∃ u, WTDig u ∧ ¬ s u := by
    by_contra h
    exact hf fun a ha => by by_contra h'; exact h ⟨a, ha, h'⟩
  obtain ⟨u, hu, hmax⟩ := exists_greatest hlin hne
  obtain ⟨h1, h2, _⟩ := incOf_struct hlin hs hu hmax
  refine ⟨Or.inr ⟨u, fun y hy => (h1 y hy).symm, hu.2, h2⟩, fun he => hu.2 ?_⟩
  rw [he]; exact h2

/-- Nothing lies strictly between a column and its increment. -/
theorem between_incOf {s : A → Prop} (hs : IsPos s) (hf : ¬ Full s) {r : A → Prop}
    (hr : IsPos r) (h1 : WMSetLe WTLe s r) (h2 : WMSetLe WTLe r (IncOf s)) :
    r = s ∨ r = IncOf s := by
  have hne : ∃ u, WTDig u ∧ ¬ s u := by
    by_contra h
    exact hf fun a ha => by by_contra h'; exact h ⟨a, ha, h'⟩
  obtain ⟨u, hu, hmax⟩ := exists_greatest hlin hne
  obtain ⟨hb, hu', ha⟩ := incOf_struct hlin hs hu hmax
  rcases h1 with h1 | ⟨x1, hag1, hsx1, hrx1⟩
  · exact Or.inl (funext fun x => propext (h1 x).symm)
  rcases h2 with h2 | ⟨x2, hag2, hrx2, htx2⟩
  · exact Or.inr (funext fun x => propext (h2 x))
  exfalso
  have hx1u : WTLe x1 u := hmax x1 ⟨hr x1 hrx1, hsx1⟩
  -- `x2 ≤ u`, since the increment holds nothing above `u`
  have hx2u : ¬ Pr u x2 := fun h => ha x2 h htx2
  rcases pr_trich hlin x1 u with hlt | rfl | hgt
  · -- `x1 < u`: the increment agrees with `s` at `x1`
    have ht1 : ¬ IncOf s x1 := fun h => hsx1 ((hb x1 hlt).1 h)
    rcases pr_trich hlin x2 x1 with h21 | rfl | h12
    · have e1 := hag1 x2 h21
      have e2 := hb x2 (pr_trans hlin h21 hlt)
      exact hrx2 (e1.1 (e2.1 htx2))
    · exact hrx2 hrx1
    · exact ht1 ((hag2 x1 h12).1 hrx1)
  · rcases pr_trich hlin x2 x1 with h21 | rfl | h12
    · exact hrx2 ((hag1 x2 h21).1 ((hb x2 h21).1 htx2))
    · exact hrx2 hrx1
    · exact hx2u h12
  · exact hgt.2 hx1u

end Lin

/-! ### On the wide tiling -/

section Tiling

variable [Finite A] (hlin : IsLinOrd (WTLe (A := A)))
include hlin

omit [Finite A] hlin [Language.wtile.Structure A] in
theorem inl_eq_inl {s t : A → Prop} : (Sum.inl s : WPoint A) = Sum.inl t ↔ s = t :=
  Sum.inl_injective.eq_iff

/-- **The successor of a column is its increment.** -/
theorem succPos_iff {s t : A → Prop} :
    SuccPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) (Sum.inl t) ↔
      IsPos s ∧ ¬ Full s ∧ t = IncOf s := by
  have hset := isLinOrd_wmSetLe (α := A) hlin
  constructor
  · rintro ⟨hs, ht, hle, hne, hbet⟩
    have hs' : IsPos s := hs
    have hne' : s ≠ t := fun h => hne (h ▸ rfl)
    have hf : ¬ Full s := by
      intro hf
      rcases hle with h | ⟨x, -, hsx, htx⟩
      · exact hne' (funext fun x => propext (h x))
      · exact hsx (hf x (ht x htx))
    obtain ⟨hlt1, hlt2⟩ := lt_incOf hlin hs' hf
    refine ⟨hs', hf, ?_⟩
    rcases hset.2.2.2 t (IncOf s) with h | h
    · rcases between_incOf hlin hs' hf ht hle h with h' | h'
      · exact absurd h'.symm hne'
      · exact h'
    · rcases hbet (Sum.inl (IncOf s)) (incOf_isPos s) hlt1 h with h' | h'
      · exact absurd ((inl_eq_inl).1 h').symm hlt2
      · exact ((inl_eq_inl).1 h').symm
  · rintro ⟨hs, hf, rfl⟩
    obtain ⟨hlt1, hlt2⟩ := lt_incOf hlin hs hf
    refine ⟨hs, incOf_isPos s, hlt1, fun h => hlt2 ((inl_eq_inl).1 h), ?_⟩
    rintro (r | r) hr h1 h2
    · rcases between_incOf hlin hs hf hr h1 h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact absurd hr id

/-- The least column is the empty one. -/
theorem minPos_iff {s : A → Prop} :
    MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) ↔ IsPos s ∧ ∀ x, ¬ s x := by
  have hset := isLinOrd_wmSetLe (α := A) hlin
  constructor
  · rintro ⟨hs, hmin⟩
    refine ⟨hs, fun x hx => ?_⟩
    have h1 : WMSetLe WTLe s (fun _ => False) := hmin (Sum.inl fun _ => False) (fun _ h => h.elim)
    have h2 := wmSetLe_of_empty hlin (s := fun _ => False) (fun _ h => h) s
    have := hset.2.2.1 _ _ h1 h2
    rw [this] at hx
    exact hx
  · rintro ⟨hs, he⟩
    refine ⟨hs, ?_⟩
    rintro (q | q) hq
    · exact wmSetLe_of_empty hlin he q
    · exact absurd hq id

/-- The greatest column is the full one. -/
theorem maxPos_iff {s : A → Prop} :
    MaxPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) ↔ IsPos s ∧ Full s := by
  have hset := isLinOrd_wmSetLe (α := A) hlin
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, ?_⟩
    by_contra hf
    obtain ⟨hlt1, hlt2⟩ := lt_incOf hlin hs hf
    have h := hmax (Sum.inl (IncOf s)) (incOf_isPos s)
    exact hlt2 (hset.2.2.1 _ _ hlt1 h)
  · rintro ⟨hs, hf⟩
    refine ⟨hs, ?_⟩
    rintro (q | q) hq
    · rcases hset.2.2.2 q s with h | h
      · exact h
      · rcases h with h | ⟨x, -, hsx, hqx⟩
        · exact Or.inl fun x => (h x).symm
        · exact absurd (hf x (hq x hqx)) hsx
    · exact absurd hq id

end Tiling

end Proof
