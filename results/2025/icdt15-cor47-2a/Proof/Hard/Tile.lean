import Proof.Hard.Grid

/-!
# Hardness, part 2: the wide tiling as rectangle constraints

A wide tiling exists iff there is a map `τ` from pairs of addresses (the cells) to tiles with
a flag, satisfying constraints that each concern a "rectangle" of cells: a set of cells (or of
pairs of cells) described digit by digit. These are the constraints a homomorphism from a
product of small structures expresses. The flag propagates the existence of an accepting
tile along the row-major order of the cells.
-/

namespace Tile

open Classical DescriptiveComplexity FirstOrder Language Structure Grid

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.multiGoal false

/-! ### The binary-number order is linear -/

section Lex

variable {A : Type} [Fintype A] {Le : A → A → Prop}

theorem isLinOrd_wmSetLe (hlin : IsLinOrd Le) : IsLinOrd (WMSetLe Le) := by
  refine ⟨fun s => Or.inl fun _ => Iff.rfl, fun s t u h1 h2 => ?_, fun s t h1 h2 => ?_,
    fun s t => ?_⟩
  · rcases h1 with h1 | ⟨x, hx1, hx2, hx3⟩
    · have : s = t := funext fun x => propext (h1 x)
      subst this; exact h2
    rcases h2 with h2 | ⟨x', hx1', hx2', hx3'⟩
    · have : t = u := funext fun x => propext (h2 x)
      subst this; exact Or.inr ⟨x, hx1, hx2, hx3⟩
    by_cases e : x = x'
    · subst e; exact absurd hx3 hx2'
    rcases lt'_or hlin e with hlt | hlt
    · exact Or.inr ⟨x, fun y hy => (hx1 y hy).trans (hx1' y (lt'_trans hlin hy hlt)), hx2,
        (hx1' x hlt).mp hx3⟩
    · exact Or.inr ⟨x', fun y hy => (hx1 y (lt'_trans hlin hy hlt)).trans (hx1' y hy),
        fun h => hx2' ((hx1 x' hlt).mp h), hx3'⟩
  · rcases h1 with h1 | ⟨x, hx1, hx2, hx3⟩
    · exact funext fun x => propext (h1 x)
    rcases h2 with h2 | ⟨x', hx1', hx2', hx3'⟩
    · exact (funext fun x => propext (h2 x)).symm
    exfalso
    by_cases e : x = x'
    · subst e; exact hx2' hx3
    rcases lt'_or hlin e with hlt | hlt
    · exact hx2 ((hx1' x hlt).mp hx3)
    · exact hx2' ((hx1 x' hlt).mp hx3')
  · by_cases h : ∃ x, ¬(s x ↔ t x)
    · obtain ⟨x, hx, hb⟩ := first_diff hlin h
      by_cases hs : s x
      · exact Or.inr (Or.inr ⟨x, fun y hy => (hb y hy).symm, fun ht => hx ⟨fun _ => ht,
          fun _ => hs⟩, hs⟩)
      · exact Or.inl (Or.inr ⟨x, hb, hs, by tauto⟩)
    · push Not at h
      exact Or.inl (Or.inl h)

end Lex

variable {A : Type} [Language.wtile.Structure A] [Fintype A]

/-- The order of the instance. -/
abbrev LeW : A → A → Prop := WTLe
/-- The digits. -/
abbrev DigW : A → Prop := WTDig

theorem isLinOrd_wtpLe (hlin : IsLinOrd (WTLe (A := A))) : IsLinOrd (wtpLe (A := A)) := by
  have hs := isLinOrd_wmSetLe hlin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (s | x)
    · exact hs.1 s
    · exact hlin.1 x
  · rintro (s | x) (t | y) (u | z) h1 h2 <;>
      first
        | exact trivial
        | exact False.elim h1
        | exact False.elim h2
        | exact hs.2.1 _ _ _ h1 h2
        | exact hlin.2.1 _ _ _ h1 h2
  · rintro (s | x) (t | y) h1 h2 <;>
      first
        | exact False.elim h1
        | exact False.elim h2
        | exact congrArg Sum.inl (hs.2.2.1 _ _ h1 h2)
        | exact congrArg Sum.inr (hlin.2.2.1 _ _ h1 h2)
  · rintro (s | x) (t | y)
    · exact hs.2.2.2 s t
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact hlin.2.2.2 x y

theorem wellFormed_iff : (wideTileData A).WellFormed ↔ IsLinOrd (WTLe (A := A)) := by
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun a => h.1 (Sum.inr a), fun a b c h1 h2 => h.2.1 (Sum.inr a) (Sum.inr b)
      (Sum.inr c) h1 h2, fun a b h1 h2 => Sum.inr_injective (h.2.2.1 _ _ h1 h2),
      fun a b => h.2.2.2 (Sum.inr a) (Sum.inr b)⟩
  · intro h
    exact ⟨isLinOrd_wtpLe h, Sum.inl fun _ => False, fun _ h => h.elim⟩

/-! ### Positions of the wide tiling -/

section Positions

variable (hlin : IsLinOrd (WTLe (A := A)))
include hlin

theorem minPos_inl {s : A → Prop} :
    MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) ↔
      Pos WTDig s ∧ ∀ x, ¬s x := by
  constructor
  · rintro ⟨hp, hmin⟩
    exact ⟨hp, le_empty_iff.mp (hmin (Sum.inl fun _ => False) fun _ h => h.elim)⟩
  · rintro ⟨hp, he⟩
    have : s = fun _ => False := funext fun x => propext ⟨fun h => he x h, False.elim⟩
    subst this
    refine ⟨hp, ?_⟩
    rintro (t | y) hq
    · exact empty_le hlin
    · exact hq.elim

theorem not_minPos_inr (x : A) : ¬MinPos (wideTileData A).Le (wideTileData A).Posn (Sum.inr x) :=
  fun h => h.1

theorem maxPos_inl {s : A → Prop} :
    MaxPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) ↔
      Pos WTDig s ∧ ∀ x, WTDig x → s x := by
  constructor
  · rintro ⟨hp, hmax⟩
    exact ⟨hp, (full_le_iff hp).mp (hmax (Sum.inl WTDig) fun _ h => h)⟩
  · rintro ⟨hp, hf⟩
    have : s = WTDig := funext fun x => propext ⟨fun h => hp x h, fun h => hf x h⟩
    subst this
    refine ⟨hp, ?_⟩
    rintro (t | y) hq
    · exact le_full hlin hq
    · exact hq.elim

theorem succPos_inl {s s' : A → Prop} :
    SuccPos (wideTileData A).Le (wideTileData A).Posn (Sum.inl s) (Sum.inl s') ↔
      Pos WTDig s ∧ Pos WTDig s' ∧ ∃ j, Carry WTLe WTDig j s s' := by
  constructor
  · rintro ⟨hs, hs', hle, hne, hbet⟩
    refine ⟨hs, hs', carry_of_succ hlin hs hs' hle (fun e => hne (congrArg Sum.inl e)) ?_⟩
    intro r hr h1 h2
    rcases hbet (Sum.inl r) hr h1 h2 with e | e
    · exact Or.inl (Sum.inl_injective e)
    · exact Or.inr (Sum.inl_injective e)
  · rintro ⟨hs, hs', j, hc⟩
    refine ⟨hs, hs', carry_le hc, fun e => carry_ne hc (Sum.inl_injective e), ?_⟩
    rintro (r | y) hr h1 h2
    · rcases carry_between hlin hc hs' hr h1 h2 with e | e
      · exact Or.inl (congrArg Sum.inl (funext fun x => propext (e x)))
      · exact Or.inr (congrArg Sum.inl (funext fun x => propext (e x)))
    · exact hr.elim

end Positions

/-! ### The bottom row -/

/-- The initial segment of the elements with a bottom-row description, up to `z`. -/
def Seg (z : A) : A → Prop := fun y => WTLe y z ∧ WTHasFirst y

/-- The symbol `F_z` exists: `z` has a description and its segment is an address. -/
def SymF (z : A) : Prop := WTHasFirst z ∧ Pos WTDig (Seg z)

/-- The symbol `R1_d` exists: a digit without a description. -/
def SymR1 (d : A) : Prop := WTDig d ∧ ¬WTHasFirst d

/-- The symbol `R2_{d,d'}` exists: two described elements, the second a digit, in order. -/
def SymR2 (d d' : A) : Prop :=
  WTHasFirst d ∧ WTHasFirst d' ∧ WTDig d' ∧ Lt' WTLe d d'

section Segments

variable (hlin : IsLinOrd (WTLe (A := A)))
include hlin

theorem seg_dichotomy {x : A → Prop} (hx : Pos WTDig x) (hne : ∃ d, x d) :
    (∃ z, WTHasFirst z ∧ ∀ y, x y ↔ Seg z y) ∨
      (∃ d, SymR1 d ∧ x d) ∨ (∃ d d', SymR2 d d' ∧ x d' ∧ ¬x d) := by
  by_cases h1 : ∃ d, SymR1 d ∧ x d
  · exact Or.inr (Or.inl h1)
  have hHF : ∀ d, x d → WTHasFirst d := by
    intro d hd
    by_contra hn
    exact h1 ⟨d, ⟨hx d hd, hn⟩, hd⟩
  obtain ⟨z, hz, hmax⟩ := exists_max hlin x hne
  by_cases h2 : ∀ y, x y ↔ Seg z y
  · exact Or.inl ⟨z, hHF z hz, h2⟩
  push Not at h2
  obtain ⟨y, hy⟩ := h2
  rcases hy with ⟨hxy, hseg⟩ | ⟨hxy, hseg⟩
  · exact absurd ⟨hmax y hxy, hHF y hxy⟩ hseg
  · have hyz : y ≠ z := fun e => hxy (e ▸ hz)
    have hlt : Lt' WTLe y z := by
      rcases lt'_or hlin hyz with h | h
      · exact h
      · exact absurd hseg.1 h.2
    exact Or.inr (Or.inr ⟨y, z, ⟨hseg.2, hHF z hz, hx z hz, hlt⟩, hz, hxy⟩)

theorem not_pattern_of_seg {x : A → Prop} {z : A} (hseg : ∀ y, x y ↔ Seg z y) :
    ¬((∃ d, SymR1 d ∧ x d) ∨ (∃ d d', SymR2 d d' ∧ x d' ∧ ¬x d)) := by
  rintro (⟨d, ⟨-, hnd⟩, hd⟩ | ⟨d, d', ⟨hd, -, -, hlt⟩, hd', hnd⟩)
  · exact hnd ((hseg d).mp hd).2
  · have h1 := ((hseg d').mp hd').1
    exact hnd ((hseg d).mpr ⟨hlin.2.1 _ _ _ hlt.1 h1, hd⟩)

theorem seg_unique {x : A → Prop} {z z' : A} (hz : WTHasFirst z) (hz' : WTHasFirst z')
    (h : ∀ y, x y ↔ Seg z y) (h' : ∀ y, x y ↔ Seg z' y) : z = z' := by
  have h1 : Seg z' z := (h' z).mp ((h z).mpr ⟨hlin.1 z, hz⟩)
  have h2 : Seg z z' := (h z').mp ((h' z').mpr ⟨hlin.1 z', hz'⟩)
  exact hlin.2.2.1 _ _ h1.1 h2.1

end Segments

/-! ### The rank of a cell -/

/-- The row-major rank of a cell. -/
noncomputable def rank (x y : A → Prop) : ℕ :=
  val WTLe WTDig y * 2 ^ ndig (WTDig (A := A)) + val WTLe WTDig x

section Rank

variable (hlin : IsLinOrd (WTLe (A := A)))
include hlin

theorem val_lt (s : A → Prop) : val WTLe WTDig s < 2 ^ ndig (WTDig (A := A)) := by
  have := val_le_full (Dig := WTDig) hlin s
  have : 1 ≤ 2 ^ ndig (WTDig (A := A)) := Nat.one_le_two_pow
  omega

theorem rank_inj {x y x' y' : A → Prop} (hx : Pos WTDig x) (hy : Pos WTDig y)
    (hx' : Pos WTDig x') (hy' : Pos WTDig y') (h : rank x y = rank x' y') : x = x' ∧ y = y' := by
  unfold rank at h
  have h1 := val_lt hlin x
  have h2 := val_lt hlin x'
  have hmod := congrArg (· % 2 ^ ndig (WTDig (A := A))) h
  simp only [Nat.mul_add_mod_of_lt h1, Nat.mul_add_mod_of_lt h2] at hmod
  have hpos : 0 < 2 ^ ndig (WTDig (A := A)) := Nat.two_pow_pos _
  have hy_eq : val WTLe WTDig y = val WTLe WTDig y' :=
    Nat.eq_of_mul_eq_mul_right hpos (by omega)
  exact ⟨val_inj hlin hx hx' hmod, val_inj hlin hy hy' hy_eq⟩

theorem rank_carry_x {j : A} {x x' : A → Prop} (y : A → Prop) (h : Carry WTLe WTDig j x x') :
    rank x' y = rank x y + 1 := by
  unfold rank; rw [val_carry hlin h]; ring

theorem rank_carry_y {j : A} {x y y' : A → Prop} (hx : Pos WTDig x)
    (hfull : ∀ d, WTDig d → x d) (h : Carry WTLe WTDig j y y') :
    rank (fun _ => False) y' = rank x y + 1 := by
  have : x = WTDig := funext fun d => propext ⟨hx d, hfull d⟩
  subst this
  unfold rank
  rw [val_carry hlin h, val_empty hlin, val_full hlin]
  have : 1 ≤ 2 ^ ndig (WTDig (A := A)) := Nat.one_le_two_pow
  rw [add_mul, one_mul]
  omega

theorem rank_eq_zero {x y : A → Prop} (hx : Pos WTDig x) (hy : Pos WTDig y)
    (h : rank x y = 0) : (∀ d, ¬x d) ∧ ∀ d, ¬y d := by
  have h0 : rank x y = rank (fun _ : A => False) (fun _ : A => False) := by
    rw [h]; unfold rank; rw [val_empty hlin]; simp
  obtain ⟨e1, e2⟩ := rank_inj hlin hx hy (fun _ h => h.elim) (fun _ h => h.elim) h0
  subst e1 e2
  exact ⟨fun _ h => h, fun _ h => h⟩

theorem rank_le_full (x y : A → Prop) : rank x y ≤ rank (WTDig (A := A)) WTDig := by
  unfold rank
  have h1 := val_le_full (Dig := WTDig) hlin x
  have h2 := val_le_full (Dig := WTDig) hlin y
  rw [val_full hlin]
  have : val WTLe WTDig y * 2 ^ ndig (WTDig (A := A)) ≤
      (2 ^ ndig (WTDig (A := A)) - 1) * 2 ^ ndig (WTDig (A := A)) :=
    Nat.mul_le_mul_right _ h2
  omega

end Rank

/-! ### The constraints -/

/-- The rectangle constraints on a map from cells to tiles with a flag. -/
def Cons (τ : (A → Prop) → (A → Prop) → A × Bool) : Prop :=
  ∀ x y, Pos WTDig x → Pos WTDig y →
    WTTile (τ x y).1 ∧
    ((∀ d, ¬x d) → (∀ d, ¬y d) → WTStart (τ x y).1 ∧ ((τ x y).2 = true → WTAcc (τ x y).1)) ∧
    ((∀ d, ¬x d) → WTEdgeL (τ x y).1) ∧
    ((∀ d, WTDig d → x d) → WTEdgeR (τ x y).1) ∧
    ((∀ d, WTDig d → x d) → (∀ d, WTDig d → y d) → (τ x y).2 = true) ∧
    (∀ z, SymF z → (∀ d, x d ↔ Seg z d) → (∀ d, ¬y d) → WTFirst z (τ x y).1) ∧
    (∀ d, SymR1 d → x d → (∀ d, ¬y d) → WTBase (τ x y).1) ∧
    (∀ d d', SymR2 d d' → x d' → ¬x d → (∀ d, ¬y d) → WTBase (τ x y).1) ∧
    (∀ j x', Carry WTLe WTDig j x x' → Pos WTDig x' →
      WTHoriz (τ x y).1 (τ x' y).1 ∧ ((τ x' y).2 = true → (τ x y).2 = true ∨ WTAcc (τ x' y).1)) ∧
    (∀ j y', Carry WTLe WTDig j y y' → Pos WTDig y' → WTVert (τ x y).1 (τ x y').1) ∧
    (∀ j y', (∀ d, WTDig d → x d) → Carry WTLe WTDig j y y' → Pos WTDig y' →
      ((τ (fun _ => False) y').2 = true → (τ x y).2 = true ∨ WTAcc (τ (fun _ => False) y').1))

/-- The constraints are satisfiable, the order being linear. -/
def Hom (A : Type) [Language.wtile.Structure A] [Fintype A] : Prop :=
  IsLinOrd (WTLe (A := A)) ∧ ∃ τ : (A → Prop) → (A → Prop) → A × Bool, Cons τ

/-! ### Soundness of the flag -/

theorem exists_acc (hlin : IsLinOrd (WTLe (A := A))) {τ : (A → Prop) → (A → Prop) → A × Bool}
    (hτ : Cons τ) : ∃ x y, Pos WTDig x ∧ Pos WTDig y ∧ WTAcc (τ x y).1 := by
  have key : ∀ n, ∀ x y, Pos WTDig x → Pos WTDig y → rank x y = n → (τ x y).2 = true →
      ∃ x y, Pos WTDig x ∧ Pos WTDig y ∧ WTAcc (τ x y).1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hx hy hr ha
      by_cases hxe : ∃ d, x d
      · obtain ⟨j, x₀, hx₀, hc⟩ := exists_pred hlin hx hxe
        rcases ((hτ x₀ y hx₀ hy).2.2.2.2.2.2.2.2.1 j x hc hx).2 ha with h | h
        · exact ih _ (by rw [← hr, rank_carry_x hlin y hc]; omega) x₀ y hx₀ hy rfl h
        · exact ⟨x, y, hx, hy, h⟩
      · push Not at hxe
        have hx0 : x = fun _ => False := funext fun d => propext ⟨fun h => hxe d h, False.elim⟩
        subst hx0
        by_cases hye : ∃ d, y d
        · obtain ⟨j, y₀, hy₀, hc⟩ := exists_pred hlin hy hye
          have hD : Pos WTDig (WTDig (A := A)) := fun _ h => h
          rcases (hτ WTDig y₀ hD hy₀).2.2.2.2.2.2.2.2.2.2 j y (fun _ h => h) hc hy ha with h | h
          · exact ih _ (by rw [← hr, rank_carry_y hlin hD (fun _ h => h) hc]; omega)
              WTDig y₀ hD hy₀ rfl h
          · exact ⟨_, y, hx, hy, h⟩
        · push Not at hye
          exact ⟨_, y, hx, hy, ((hτ _ y hx hy).2.1 (fun _ h => h) hye).2 ha⟩
  have hD : Pos WTDig (WTDig (A := A)) := fun _ h => h
  exact key _ WTDig WTDig hD hD rfl ((hτ _ _ hD hD).2.2.2.2.1 (fun _ h => h) (fun _ h => h))

end Tile
