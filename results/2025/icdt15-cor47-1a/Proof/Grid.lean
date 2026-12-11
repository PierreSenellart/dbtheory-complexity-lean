import Proof.Char
import DescriptiveComplexity.Problems.Wide.Tiling
import DescriptiveComplexity.Problems.Wide.Increment

/-!
# The grid of a wide tiling, as subsets of its digits

The positions of `DescriptiveComplexity.WideTiling` are the subsets of the digits; their
order is the binary-number order, the least digit being the most significant. Here the
extremal positions and the successor are characterized coordinatewise (`Proof.IncrAt`), which
is what a direct product can express.
-/

set_option linter.unusedSectionVars false

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure

variable {A : Type} [Language.wtile.Structure A]

/-- The digits. -/
abbrev Dg (A : Type) [Language.wtile.Structure A] := {a : A // WTDig a}

/-- The order on digits. -/
def LeD (a b : Dg A) : Prop := WTLe a.1 b.1

/-- The address of a set of digits. -/
def addr (X : Dg A → Prop) : A → Prop := fun a => ∃ h : WTDig a, X ⟨a, h⟩

/-- One coordinate of an increment with carry position `i`. -/
def IncrP (j i : A) (P P' : Prop) : Prop :=
  (WMLt WTLe i j → P ∧ ¬P') ∧ (j = i → ¬P ∧ P') ∧ (WMLt WTLe j i → (P ↔ P'))

/-- The increment with carry position `i`, coordinatewise. -/
def IncrAt (i : Dg A) (X X' : Dg A → Prop) : Prop := ∀ j : Dg A, IncrP j.1 i.1 (X j) (X' j)

theorem isLinOrd_leD (h : IsLinOrd (WTLe (A := A))) : IsLinOrd (LeD (A := A)) :=
  ⟨fun a => h.1 a.1, fun a b c => h.2.1 a.1 b.1 c.1,
    fun a b h1 h2 => Subtype.ext (h.2.2.1 a.1 b.1 h1 h2), fun a b => h.2.2.2 a.1 b.1⟩

theorem wmLt_leD {a b : Dg A} : WMLt LeD a b ↔ WMLt WTLe a.1 b.1 := Iff.rfl

theorem trich (h : IsLinOrd (WTLe (A := A))) (a b : A) :
    WMLt WTLe a b ∨ a = b ∨ WMLt WTLe b a := by
  rcases h.2.2.2 a b with h1 | h1
  · by_cases h2 : WTLe b a
    · exact Or.inr (Or.inl (h.2.2.1 a b h1 h2))
    · exact Or.inl ⟨h1, h2⟩
  · by_cases h2 : WTLe a b
    · exact Or.inr (Or.inl (h.2.2.1 a b h2 h1))
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem wmLt_asymm {a b : A} (h : WMLt WTLe a b) : ¬WMLt WTLe b a := fun h' => h.2 h'.1

theorem wmLt_irrefl {a : A} (h : WMLt WTLe a a) : False := h.2 h.1

theorem wmLt_trans (hl : IsLinOrd (WTLe (A := A))) {a b c : A} (h1 : WMLt WTLe a b)
    (h2 : WMLt WTLe b c) : WMLt WTLe a c :=
  ⟨hl.2.1 a b c h1.1 h2.1, fun h => h1.2 (hl.2.1 b c a h2.1 h)⟩

theorem incrAt_iff (hl : IsLinOrd (WTLe (A := A))) (X X' : Dg A → Prop) :
    WMIncr LeD X X' ↔ ∃ i, IncrAt i X X' := by
  constructor
  · rintro ⟨u, hu, habove, ht⟩
    refine ⟨u, fun j => ⟨fun hlt => ?_, fun heq => ?_, fun hlt => ?_⟩⟩
    · refine ⟨habove j hlt, fun hj => ?_⟩
      rcases (ht j).mp hj with rfl | ⟨-, hn⟩
      · exact wmLt_irrefl hlt
      · exact hn hlt
    · have : j = u := Subtype.ext heq
      subst this
      exact ⟨hu, (ht j).mpr (Or.inl rfl)⟩
    · rw [ht j]
      constructor
      · intro hj; exact Or.inr ⟨hj, wmLt_asymm hlt⟩
      · rintro (rfl | ⟨hj, -⟩)
        · exact absurd hlt wmLt_irrefl
        · exact hj
  · rintro ⟨i, hi⟩
    refine ⟨i, ((hi i).2.1 rfl).1, fun v hv => ((hi v).1 hv).1, fun v => ?_⟩
    rcases trich hl v.1 i.1 with h | h | h
    · rw [← (hi v).2.2 h]
      constructor
      · intro hv; exact Or.inr ⟨hv, wmLt_asymm h⟩
      · rintro (rfl | ⟨hv, -⟩)
        · exact absurd h wmLt_irrefl
        · exact hv
    · have : v = i := Subtype.ext h
      subst this
      exact iff_of_true ((hi v).2.1 rfl).2 (Or.inl rfl)
    · refine iff_of_false ((hi v).1 h).2 ?_
      rintro (rfl | ⟨-, hn⟩)
      · exact wmLt_irrefl h
      · exact hn h

/-! ### Positions and their order -/

theorem posn_iff (p : WPoint A) :
    (wideTileData A).Posn p ↔ ∃ X : Dg A → Prop, p = Sum.inl (addr X) := by
  rcases p with s | x
  · constructor
    · intro h
      refine ⟨fun j => s j.1, congrArg Sum.inl (funext fun a => propext ⟨fun ha =>
        ⟨h a ha, ha⟩, fun ⟨_, ha⟩ => ha⟩)⟩
    · rintro ⟨X, hX⟩
      cases hX
      exact fun a ⟨ha, _⟩ => ha
  · exact iff_of_false (fun h => h) (by rintro ⟨X, hX⟩; cases hX)

theorem addr_injective : Function.Injective (addr (A := A)) := by
  intro X Y h
  funext j
  have := congrFun h j.1
  simp only [addr] at this
  exact propext ⟨fun hx => (this.mp ⟨j.2, hx⟩).2, fun hy => (this.mpr ⟨j.2, hy⟩).2⟩

theorem le_addr_iff (X Y : Dg A → Prop) :
    (wideTileData A).Le (Sum.inl (addr X)) (Sum.inl (addr Y)) ↔ WMSetLe LeD X Y := by
  change WMSetLe WTLe (addr X) (addr Y) ↔ _
  constructor
  · rintro (hag | ⟨x, hb, hs, ht⟩)
    · exact Or.inl fun j => by
        have := hag j.1
        exact ⟨fun h => (this.mp ⟨j.2, h⟩).2, fun h => (this.mpr ⟨j.2, h⟩).2⟩
    · obtain ⟨hx, hxY⟩ := ht
      refine Or.inr ⟨⟨x, hx⟩, fun y hy => ?_, fun h => hs ⟨hx, h⟩, hxY⟩
      have := hb y.1 hy
      exact ⟨fun h => (this.mp ⟨y.2, h⟩).2, fun h => (this.mpr ⟨y.2, h⟩).2⟩
  · rintro (hag | ⟨x, hb, hs, ht⟩)
    · refine Or.inl fun a => ⟨fun ⟨ha, h⟩ => ⟨ha, (hag _).mp h⟩, fun ⟨ha, h⟩ => ⟨ha, (hag _).mpr h⟩⟩
    · refine Or.inr ⟨x.1, fun y hy => ?_, fun ⟨_, h⟩ => hs h, ⟨x.2, ht⟩⟩
      constructor
      · rintro ⟨hy', h⟩; exact ⟨hy', (hb ⟨y, hy'⟩ hy).mp h⟩
      · rintro ⟨hy', h⟩; exact ⟨hy', (hb ⟨y, hy'⟩ hy).mpr h⟩

variable [Finite A]

theorem isLinOrd_setD (hl : IsLinOrd (WTLe (A := A))) : IsLinOrd (WMSetLe (LeD (A := A))) :=
  isLinOrd_wmSetLe (isLinOrd_leD hl)

theorem minPos_iff (hl : IsLinOrd (WTLe (A := A))) (X : Dg A → Prop) :
    MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl (addr X)) ↔ ∀ j, ¬X j := by
  have hlin := isLinOrd_setD hl
  constructor
  · rintro ⟨-, hmin⟩ j hj
    have h1 := (le_addr_iff X (fun _ => False)).mp (hmin _ ((posn_iff _).mpr ⟨_, rfl⟩))
    have h2 := wmSetLe_of_empty (isLinOrd_leD hl) (s := fun _ => False) (fun _ h => h) X
    have := hlin.2.2.1 _ _ h1 h2
    rw [this] at hj; exact hj
  · intro h
    refine ⟨(posn_iff _).mpr ⟨X, rfl⟩, fun q hq => ?_⟩
    obtain ⟨Y, rfl⟩ := (posn_iff q).mp hq
    exact (le_addr_iff X Y).mpr (wmSetLe_of_empty (isLinOrd_leD hl) h Y)

theorem maxPos_iff (hl : IsLinOrd (WTLe (A := A))) (X : Dg A → Prop) :
    MaxPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl (addr X)) ↔ ∀ j, X j := by
  have hlin := isLinOrd_setD hl
  constructor
  · rintro ⟨-, hmax⟩ j
    have h1 := (le_addr_iff (fun _ => True) X).mp (hmax _ ((posn_iff _).mpr ⟨_, rfl⟩))
    have h2 := wmSetLe_of_full (isLinOrd_leD hl) (t := fun _ => True) (fun _ => trivial) X
    have := hlin.2.2.1 _ _ h1 h2
    rw [← this]; trivial
  · intro h
    refine ⟨(posn_iff _).mpr ⟨X, rfl⟩, fun q hq => ?_⟩
    obtain ⟨Y, rfl⟩ := (posn_iff q).mp hq
    exact (le_addr_iff Y X).mpr (wmSetLe_of_full (isLinOrd_leD hl) h Y)

theorem wmSetLt_self {α : Type} {Le : α → α → Prop} (s : α → Prop) : ¬WMSetLt Le s s :=
  fun ⟨_, _, h1, h2⟩ => h1 h2

theorem wmSetLe_of_incr (hl : IsLinOrd (WTLe (A := A))) {X X' : Dg A → Prop}
    (hi : WMIncr LeD X X') : WMSetLt LeD X X' :=
  (wmSetLt_iff_of_wmIncr (isLinOrd_leD hl) hi X).mpr ((isLinOrd_setD hl).1 X)

theorem succPos_iff (hl : IsLinOrd (WTLe (A := A))) (X X' : Dg A → Prop) :
    SuccPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl (addr X)) (Sum.inl (addr X')) ↔
      ∃ i, IncrAt i X X' := by
  have hlin := isLinOrd_setD hl
  have hlD := isLinOrd_leD hl
  rw [← incrAt_iff hl]
  constructor
  · rintro ⟨-, -, hle, hne, hbetw⟩
    rw [le_addr_iff] at hle
    have hne' : X ≠ X' := fun h => hne (by rw [h])
    have hfull : ∃ x, ¬X x := by
      by_contra hno
      push_neg at hno
      have h2 := wmSetLe_of_full hlD (t := X) hno X'
      exact hne' (hlin.2.2.1 _ _ hle h2)
    obtain ⟨t', hi⟩ := exists_wmIncr hlD hfull
    have hlt := wmSetLe_of_incr hl hi
    -- `X'` is between `X` and `t'`, or above `t'`
    rcases hlin.2.2.2 X' t' with hc | hc
    · -- X < X' ≤ t' : then X' = t'
      have hXX' : WMSetLt LeD X X' := (wmLt_wmSetLe_iff hlD X X').mp ⟨hle, fun h =>
        hne' (hlin.2.2.1 _ _ hle h)⟩
      by_cases heq : X' = t'
      · rw [heq]; exact hi
      · have hlt' : WMSetLt LeD X' t' := (wmLt_wmSetLe_iff hlD X' t').mp ⟨hc, fun h =>
          heq (hlin.2.2.1 _ _ hc h)⟩
        have := (wmSetLt_iff_of_wmIncr hlD hi X').mp hlt'
        exact absurd (hlin.2.2.1 _ _ hle this) hne'
    · -- t' ≤ X' : t' is between, so t' = X or t' = X'
      have h1 : (wideTileData A).Le (Sum.inl (addr X)) (Sum.inl (addr t')) :=
        (le_addr_iff X t').mpr (Or.inr hlt)
      have h2 : (wideTileData A).Le (Sum.inl (addr t')) (Sum.inl (addr X')) :=
        (le_addr_iff t' X').mpr hc
      rcases hbetw _ ((posn_iff _).mpr ⟨t', rfl⟩) h1 h2 with h | h
      · have := addr_injective (Sum.inl_injective h)
        rw [this] at hlt; exact absurd hlt (wmSetLt_self X)
      · have := addr_injective (Sum.inl_injective h)
        rw [← this]; exact hi
  · intro hi
    have hlt := wmSetLe_of_incr hl hi
    have hne : X ≠ X' := fun h => wmSetLt_self (Le := LeD) X' (h ▸ hlt)
    refine ⟨(posn_iff _).mpr ⟨X, rfl⟩, (posn_iff _).mpr ⟨X', rfl⟩,
      (le_addr_iff X X').mpr (Or.inr hlt), fun h => hne (addr_injective (Sum.inl_injective h)),
      fun r hr h1 h2 => ?_⟩
    obtain ⟨Y, rfl⟩ := (posn_iff r).mp hr
    rw [le_addr_iff] at h1 h2
    by_cases hY : Y = X'
    · exact Or.inr (by rw [hY])
    · have hlt' : WMSetLt LeD Y X' := (wmLt_wmSetLe_iff hlD Y X').mp ⟨h2, fun h =>
        hY (hlin.2.2.1 _ _ h2 h)⟩
      have := (wmSetLt_iff_of_wmIncr hlD hi Y).mp hlt'
      exact Or.inl (by rw [hlin.2.2.1 _ _ this h1])

end Proof
