import DescriptiveComplexity.Problems.Wide.Tiling
import DescriptiveComplexity.Problems.Wide.Increment
import DescriptiveComplexity.Problems.Wide.WellFormed

/-!
# The grid of a wide tiling, as binary counters

The positions of `WideTiling` are the sets of digits, in the binary-number order. With the
order of the instance linear, the least position is the empty set, the greatest is the set
of all digits, and the next position is obtained by a binary increment with a carry digit.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

section General

variable {α : Type} {Le : α → α → Prop}

theorem lt_trichotomy' (h : IsLinOrd Le) (a b : α) : WMLt Le a b ∨ a = b ∨ WMLt Le b a := by
  rcases h.2.2.2 a b with hab | hba
  · by_cases hba : Le b a
    · exact Or.inr (Or.inl (h.2.2.1 a b hab hba))
    · exact Or.inl ⟨hab, hba⟩
  · by_cases hab : Le a b
    · exact Or.inr (Or.inl (h.2.2.1 a b hab hba))
    · exact Or.inr (Or.inr ⟨hba, hab⟩)

theorem wmLt_trans (h : IsLinOrd Le) {a b c : α} (h1 : WMLt Le a b) (h2 : WMLt Le b c) :
    WMLt Le a c :=
  ⟨h.2.1 _ _ _ h1.1 h2.1, fun hca => h1.2 (h.2.1 _ _ _ h2.1 hca)⟩

theorem wmLt_irrefl (a : α) : ¬ WMLt Le a a := fun h => h.2 h.1

theorem wmLt_asymm {a b : α} (h1 : WMLt Le a b) (h2 : WMLt Le b a) : False := h1.2 h2.1

/-- Two sets agreeing everywhere are equal. -/
theorem set_ext {s t : α → Prop} (h : ∀ x, s x ↔ t x) : s = t := funext fun x => propext (h x)

/-- The strict comparison of distinct addresses. -/
theorem wmSetLe_iff_of_ne {s t : α → Prop} (hne : s ≠ t) :
    WMSetLe Le s t ↔ ∃ x, (∀ y, WMLt Le y x → (s y ↔ t y)) ∧ ¬s x ∧ t x := by
  constructor
  · rintro (h | h)
    · exact absurd (set_ext h) hne
    · exact h
  · exact Or.inr

theorem wmSetLe_of_witness {s t : α → Prop} {x : α} (h1 : ∀ y, WMLt Le y x → (s y ↔ t y))
    (h2 : ¬s x) (h3 : t x) : WMSetLe Le s t := Or.inr ⟨x, h1, h2, h3⟩

variable [Finite α]

theorem wmSetLe_of_subset' (h : IsLinOrd Le) {s t : α → Prop} (hsub : ∀ x, s x → t x) :
    WMSetLe Le s t := by
  rcases Classical.em (∃ x, ¬(s x ↔ t x)) with hne | hno
  · obtain ⟨x, hx, hmin⟩ := exists_least h hne
    refine Or.inr ⟨x, fun y hy => not_not.mp fun hc => hy.2 (hmin y hc), fun hc => ?_, ?_⟩
    · exact hx (iff_of_true hc (hsub x hc))
    · by_contra hc
      exact hx (iff_of_false (fun hs => hc (hsub x hs)) hc)
  · exact Or.inl fun z => not_not.mp fun hc => hno ⟨z, hc⟩

end General

/-! ### Positions of the wide tiling -/

section Wide

variable {A : Type} [Language.wtile.Structure A]

/-- The instance's own order is linear. -/
abbrev Lin (A : Type) [Language.wtile.Structure A] : Prop := IsLinOrd (WTLe (A := A))

/-- A set of digits. -/
def IsDigSet (s : A → Prop) : Prop := ∀ x, s x → WTDig x

/-- The carry pattern of a binary increment, at the digit `d`. -/
def Carry (s s' : A → Prop) (d : A) : Prop :=
  WTDig d ∧ ¬ s d ∧ s' d ∧ (∀ y, WTDig y → WMLt WTLe y d → (s y ↔ s' y)) ∧
    (∀ y, WTDig y → WMLt WTLe d y → s y ∧ ¬ s' y)

theorem wtpPosn_iff (p : WPoint A) : wtpPosn p ↔ ∃ s, p = Sum.inl s ∧ IsDigSet s := by
  rcases p with s | x
  · exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨t, ht, h⟩ => by cases ht; exact h⟩
  · exact ⟨fun h => h.elim, fun ⟨t, ht, _⟩ => by cases ht⟩

variable [Finite A]

theorem isLinOrd_wtpLe (h : Lin A) : IsLinOrd (wtpLe (A := A)) := by
  have hs := isLinOrd_wmSetLe h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (s | x)
    · exact hs.1 s
    · exact h.1 x
  · rintro (s | x) (t | y) (u | z) h1 h2 <;>
      first
        | exact trivial
        | exact False.elim h1
        | exact False.elim h2
        | exact hs.2.1 _ _ _ h1 h2
        | exact h.2.1 _ _ _ h1 h2
  · rintro (s | x) (t | y) h1 h2 <;>
      first
        | exact False.elim h1
        | exact False.elim h2
        | exact congrArg Sum.inl (hs.2.2.1 _ _ h1 h2)
        | exact congrArg Sum.inr (h.2.2.1 _ _ h1 h2)
  · rintro (s | x) (t | y)
    · exact hs.2.2.2 s t
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact h.2.2.2 x y

theorem wellFormed_iff_lin : (wideTileData A).WellFormed ↔ Lin A := by
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun a => h.1 (Sum.inr a), fun a b c h1 h2 => h.2.1 (Sum.inr a) (Sum.inr b) (Sum.inr c)
      h1 h2, fun a b h1 h2 => ?_, fun a b => h.2.2.2 (Sum.inr a) (Sum.inr b)⟩
    have := h.2.2.1 (Sum.inr a) (Sum.inr b) h1 h2
    exact Sum.inr_injective this
  · intro h
    exact ⟨isLinOrd_wtpLe h, ⟨Sum.inl fun _ => False, fun _ hc => hc.elim⟩⟩

variable (hL : Lin A)
include hL

theorem minPos_iff (p : WPoint A) :
    MinPos (wideTileData A).Le (wideTileData A).Posn p ↔ p = Sum.inl (fun _ => False) := by
  have hs := isLinOrd_wmSetLe hL
  constructor
  · rintro ⟨hp, hmin⟩
    obtain ⟨s, rfl, hsd⟩ := (wtpPosn_iff p).mp hp
    have h1 : WMSetLe WTLe s (fun _ => False) := hmin (Sum.inl fun _ => False) (fun _ hc => hc.elim)
    have h2 : WMSetLe WTLe (fun _ => False) s := wmSetLe_of_empty hL (fun _ hc => hc) s
    rw [hs.2.2.1 _ _ h1 h2]
  · rintro rfl
    refine ⟨fun _ hc => hc.elim, fun q hq => ?_⟩
    obtain ⟨t, rfl, -⟩ := (wtpPosn_iff q).mp hq
    exact wmSetLe_of_empty hL (fun _ hc => hc) t

theorem maxPos_iff (p : WPoint A) :
    MaxPos (wideTileData A).Le (wideTileData A).Posn p ↔ p = Sum.inl (fun x => WTDig x) := by
  have hs := isLinOrd_wmSetLe hL
  constructor
  · rintro ⟨hp, hmax⟩
    obtain ⟨s, rfl, hsd⟩ := (wtpPosn_iff p).mp hp
    have h1 : WMSetLe WTLe (fun x => WTDig x) s := hmax (Sum.inl fun x => WTDig x) (fun _ hc => hc)
    have h2 : WMSetLe WTLe s (fun x => WTDig x) := wmSetLe_of_subset' hL hsd
    rw [hs.2.2.1 _ _ h2 h1]
  · rintro rfl
    refine ⟨fun _ hc => hc, fun q hq => ?_⟩
    obtain ⟨t, rfl, ht⟩ := (wtpPosn_iff q).mp hq
    exact wmSetLe_of_subset' hL ht

/-- **The next position is the binary increment.** -/
theorem succPos_iff {s s' : A → Prop} (hs : IsDigSet s) (hs' : IsDigSet s') :
    SuccPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) (Sum.inl s') ↔
      ∃ d, Carry s s' d := by
  constructor
  · rintro ⟨-, -, hle, hne, hbet⟩
    have hne' : s ≠ s' := fun h => hne (congrArg Sum.inl h)
    obtain ⟨d, hagree, hsd, hs'd⟩ := (wmSetLe_iff_of_ne hne').mp hle
    refine ⟨d, hs' d hs'd, hsd, hs'd, fun y _ hy => hagree y hy, fun y hy hdy => ?_⟩
    have hyd : y ≠ d := fun h => wmLt_irrefl (Le := WTLe) d (h ▸ hdy)
    constructor
    · by_contra hsy
      let r : A → Prop := fun z => s z ∨ z = y
      have hr : IsDigSet r := fun z hz => hz.elim (hs z) (fun h => h ▸ hy)
      have h1 : WMSetLe WTLe s r := wmSetLe_of_witness (x := y) (fun z hz => by
        have : z ≠ y := fun h => wmLt_irrefl (Le := WTLe) y (h ▸ hz)
        simp [r, this]) hsy (Or.inr rfl)
      have h2 : WMSetLe WTLe r s' := wmSetLe_of_witness (x := d) (fun z hz => by
        have : z ≠ y := fun h => wmLt_asymm (h ▸ hz) hdy
        simp only [r, this, or_false]; exact hagree z hz)
        (by simp only [r, hyd.symm, or_false]; exact hsd) hs'd
      rcases hbet (Sum.inl r) hr h1 h2 with h | h
      · have := congrFun (Sum.inl_injective h) y
        simp only [r, or_true, eq_iff_iff, true_iff] at this
        exact hsy this
      · have := congrFun (Sum.inl_injective h) d
        simp only [r, eq_iff_iff] at this
        exact hsd (this.mpr hs'd |>.resolve_right hyd.symm)
    · intro hs'y
      let r : A → Prop := fun z => s' z ∧ z ≠ y
      have hr : IsDigSet r := fun z hz => hs' z hz.1
      have h1 : WMSetLe WTLe r s' := wmSetLe_of_witness (x := y) (fun z hz => by
        have : z ≠ y := fun h => wmLt_irrefl (Le := WTLe) y (h ▸ hz)
        simp [r, this]) (fun h => h.2 rfl) hs'y
      have h2 : WMSetLe WTLe s r := wmSetLe_of_witness (x := d) (fun z hz => by
        have : z ≠ y := fun h => wmLt_asymm (h ▸ hz) hdy
        simp only [r, this, ne_eq, not_false_eq_true, and_true]; exact hagree z hz)
        hsd ⟨hs'd, hyd.symm⟩
      rcases hbet (Sum.inl r) hr h2 h1 with h | h
      · have := congrFun (Sum.inl_injective h) d
        simp only [r, eq_iff_iff] at this
        exact hsd (this.mp ⟨hs'd, hyd.symm⟩)
      · have := congrFun (Sum.inl_injective h) y
        simp only [r, eq_iff_iff] at this
        exact (this.mpr hs'y).2 rfl
  · rintro ⟨d, hd, hsd, hs'd, hbelow, habove⟩
    have hagree : ∀ y, WMLt WTLe y d → (s y ↔ s' y) := by
      intro y hy
      by_cases hy' : WTDig y
      · exact hbelow y hy' hy
      · exact iff_of_false (fun h => hy' (hs y h)) (fun h => hy' (hs' y h))
    refine ⟨hs, hs', wmSetLe_of_witness hagree hsd hs'd, fun h => ?_, fun r hr h1 h2 => ?_⟩
    · have := congrFun (Sum.inl_injective h) d
      simp only [eq_iff_iff] at this
      exact hsd (this.mpr hs'd)
    obtain ⟨r, rfl, hrd⟩ := (wtpPosn_iff r).mp hr
    by_cases hrs : r = s
    · exact Or.inl (congrArg Sum.inl hrs)
    by_cases hrs' : r = s'
    · exact Or.inr (congrArg Sum.inl hrs')
    exfalso
    obtain ⟨a, ha1, ha2, ha3⟩ := (wmSetLe_iff_of_ne (Ne.symm hrs)).mp h1
    obtain ⟨b, hb1, hb2, hb3⟩ := (wmSetLe_iff_of_ne hrs').mp h2
    rcases lt_trichotomy' hL a d with had | rfl | hda
    · have hs'a : ¬ s' a := fun h => ha2 ((hbelow a (hrd a ha3) had).mpr h)
      rcases lt_trichotomy' hL b a with hba | rfl | hab
      · have e1 := ha1 b hba
        have e2 := hbelow b (hs' b hb3) (wmLt_trans hL hba had)
        exact hb2 (e1.mp (e2.mpr hb3))
      · exact hb2 ha3
      · exact hs'a ((hb1 a hab).mp ha3)
    · rcases lt_trichotomy' hL b a with hba | rfl | hab
      · have e1 := ha1 b hba
        have e2 := hbelow b (hs' b hb3) hba
        exact hb2 (e1.mp (e2.mpr hb3))
      · exact hb2 ha3
      · exact (habove b (hs' b hb3) hab).2 hb3
    · exact ha2 (habove a (hrd a ha3) hda).1

/-- **Induction along the positions**, from the empty one by increments. -/
theorem pos_induction (P : (A → Prop) → Prop) (h0 : P fun _ => False)
    (hstep : ∀ s s', IsDigSet s → IsDigSet s' → (∃ d, Carry s s' d) → P s → P s') :
    ∀ s, IsDigSet s → P s := by
  have hlin := isLinOrd_wtpLe hL
  let := hlin.toLinearOrder
  have key : ∀ p : WPoint A, wtpPosn p → ∀ s, p = Sum.inl s → P s := by
    intro p
    induction p using WellFoundedLT.induction with
    | _ p ih =>
      intro hp s hps
      subst hps
      by_cases hmin : MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s)
      · rw [minPos_iff hL] at hmin
        rw [Sum.inl_injective hmin]; exact h0
      · obtain ⟨q, hq⟩ := exists_predPos (isLinOrd_wtpLe hL) hp hmin
        obtain ⟨t, rfl, ht⟩ := (wtpPosn_iff q).mp hq.1
        have hlt : (Sum.inl t : WPoint A) < Sum.inl s := lt_of_le_of_ne hq.2.2.1 hq.2.2.2.1
        exact hstep t s ht hp ((succPos_iff hL ht hp).mp hq) (ih _ hlt hq.1 t rfl)
  exact fun s hs => key (Sum.inl s) hs s rfl

/-- The cell of an element on the file of the bottom row is determined by the element. -/
theorem fileSeg_inj {s : A → Prop} {u u' : A} (h : WMFileSeg WTLe WTHasFirst s u)
    (h' : WMFileSeg WTLe WTHasFirst s u') (hu : WTHasFirst u) (hu' : WTHasFirst u') : u = u' := by
  have h1 : s u := (h u).mpr ⟨hL.1 u, hu⟩
  have h2 : s u' := (h' u').mpr ⟨hL.1 u', hu'⟩
  exact hL.2.2.1 _ _ ((h' u).mp h1).1 ((h u').mp h2).1

end Wide

end Proof
