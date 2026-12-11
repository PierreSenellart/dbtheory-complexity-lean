import Proof.MemKernel
import DescriptiveComplexity.Problems.Wide.TilingHard

/-!
# Hardness, part 1: binary addresses

Addresses are sets of digits, ordered as binary numbers whose most significant digit is the
least one for `Le` (`WMSetLe`). The successor of an address is described by a carry at a
digit; the least and greatest addresses are the empty and the full one; and the value of an
address, a number, counts along the successor.
-/

namespace Grid

open Classical DescriptiveComplexity

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.multiGoal false

variable {A : Type} [Fintype A] {Le : A → A → Prop} {Dig : A → Prop}

/-- Strict comparison. -/
def Lt' (Le : A → A → Prop) (x y : A) : Prop := Le x y ∧ ¬Le y x

/-- An address: a set of digits. -/
def Pos (Dig : A → Prop) (s : A → Prop) : Prop := ∀ x, s x → Dig x

/-- `s'` is `s + 1`, the carry stopping at the digit `j`. -/
def Carry (Le : A → A → Prop) (Dig : A → Prop) (j : A) (s s' : A → Prop) : Prop :=
  Dig j ∧ ¬s j ∧ s' j ∧ (∀ y, Lt' Le y j → (s y ↔ s' y)) ∧
    (∀ y, Lt' Le j y → Dig y → s y ∧ ¬s' y)

section Lin

variable (hlin : IsLinOrd Le)
include hlin

theorem lt'_or {x y : A} (h : x ≠ y) : Lt' Le x y ∨ Lt' Le y x := by
  rcases hlin.2.2.2 x y with h1 | h1
  · by_cases h2 : Le y x
    · exact absurd (hlin.2.2.1 x y h1 h2) h
    · exact Or.inl ⟨h1, h2⟩
  · by_cases h2 : Le x y
    · exact absurd (hlin.2.2.1 x y h2 h1) h
    · exact Or.inr ⟨h1, h2⟩

theorem lt'_trans {x y z : A} (h1 : Lt' Le x y) (h2 : Lt' Le y z) : Lt' Le x z :=
  ⟨hlin.2.1 _ _ _ h1.1 h2.1, fun h => h1.2 (hlin.2.1 _ _ _ h2.1 h)⟩

theorem lt'_asymm {x y : A} (h1 : Lt' Le x y) (h2 : Lt' Le y x) : False := h1.2 h2.1

theorem lt'_irrefl (x : A) : ¬Lt' Le x x := fun h => h.2 h.1

/-- A minimal element of a nonempty set, for `Le`. -/
theorem exists_min (S : A → Prop) (hne : ∃ x, S x) : ∃ x, S x ∧ ∀ y, S y → Le x y := by
  letI := hlin.toLinearOrder
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image {x | S x} id (Set.toFinite _) hne
  exact ⟨x, hx, fun y hy => hmin y hy⟩

/-- A maximal element of a nonempty set, for `Le`. -/
theorem exists_max (S : A → Prop) (hne : ∃ x, S x) : ∃ x, S x ∧ ∀ y, S y → Le y x := by
  letI := hlin.toLinearOrder
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image {x | S x} id (Set.toFinite _) hne
  exact ⟨x, hx, fun y hy => hmax y hy⟩

/-- The first digit at which two different addresses differ. -/
theorem first_diff {s t : A → Prop} (hne : ∃ x, ¬(s x ↔ t x)) :
    ∃ x, ¬(s x ↔ t x) ∧ ∀ y, Lt' Le y x → (s y ↔ t y) := by
  obtain ⟨x, hx, hmin⟩ := exists_min hlin (fun x => ¬(s x ↔ t x)) hne
  refine ⟨x, hx, fun y hy => ?_⟩
  by_contra h
  exact hy.2 (hmin y h)

/-! ### Least and greatest addresses -/

theorem empty_le {t : A → Prop} : WMSetLe Le (fun _ => False) t := by
  by_cases h : ∃ x, ¬((fun _ => False) x ↔ t x)
  · obtain ⟨x, hx, hb⟩ := first_diff hlin h
    refine Or.inr ⟨x, hb, fun h => h, ?_⟩
    by_contra ht
    exact hx ⟨fun h => h.elim, fun h => ht h⟩
  · push Not at h
    exact Or.inl h

omit hlin in
theorem le_empty_iff {s : A → Prop} : WMSetLe Le s (fun _ => False) ↔ ∀ x, ¬s x := by
  constructor
  · rintro (h | ⟨x, -, -, h⟩)
    · exact fun x hx => (h x).mp hx
    · exact h.elim
  · intro h
    exact Or.inl fun x => ⟨fun hx => h x hx, fun h => h.elim⟩

theorem le_full {t : A → Prop} (ht : Pos Dig t) : WMSetLe Le t Dig := by
  by_cases h : ∃ x, ¬(t x ↔ Dig x)
  · obtain ⟨x, hx, hb⟩ := first_diff hlin h
    refine Or.inr ⟨x, hb, ?_, ?_⟩
    · intro htx; exact hx ⟨fun _ => ht x htx, fun _ => htx⟩
    · by_contra hd; exact hx ⟨fun htx => absurd (ht x htx) hd, fun hd' => absurd hd' hd⟩
  · push Not at h
    exact Or.inl h

omit hlin in
theorem full_le_iff {s : A → Prop} (hs : Pos Dig s) : WMSetLe Le Dig s ↔ ∀ x, Dig x → s x := by
  constructor
  · rintro (h | ⟨x, -, h1, h2⟩)
    · exact fun x hx => (h x).mp hx
    · exact absurd (hs x h2) h1
  · intro h
    exact Or.inl fun x => ⟨fun hx => h x hx, fun hx => hs x hx⟩

/-! ### The successor -/

omit hlin in
theorem carry_le {j : A} {s s' : A → Prop} (h : Carry Le Dig j s s') : WMSetLe Le s s' :=
  Or.inr ⟨j, h.2.2.2.1, h.2.1, h.2.2.1⟩

omit hlin in
theorem carry_ne {j : A} {s s' : A → Prop} (h : Carry Le Dig j s s') : s ≠ s' := by
  intro e; rw [e] at h; exact h.2.1 h.2.2.1

/-- Nothing lies strictly between an address and its carry successor. -/
theorem carry_between {j : A} {s s' r : A → Prop} (h : Carry Le Dig j s s') (hs' : Pos Dig s')
    (hr : Pos Dig r) (h1 : WMSetLe Le s r) (h2 : WMSetLe Le r s') :
    (∀ x, r x ↔ s x) ∨ (∀ x, r x ↔ s' x) := by
  obtain ⟨hj, hsj, hs'j, hlow, hhigh⟩ := h
  rcases h1 with h1 | ⟨x, hx1, hx2, hx3⟩
  · exact Or.inl fun x => (h1 x).symm
  rcases h2 with h2 | ⟨x', hx1', hx2', hx3'⟩
  · exact Or.inr h2
  exfalso
  by_cases hxj : x = j
  · subst hxj
    by_cases hx'x : x' = x
    · subst hx'x; exact hx2' hx3
    rcases lt'_or hlin hx'x with hlt | hlt
    · exact hx2' ((hx1 x' hlt).mp ((hlow x' hlt).mpr hx3'))
    · exact (hhigh x' hlt (hs' x' hx3')).2 hx3'
  · rcases lt'_or hlin hxj with hlt | hlt
    · have hsx' : ¬s' x := fun h' => hx2 ((hlow x hlt).mpr h')
      by_cases hx'x : x' = x
      · subst hx'x; exact hx2' hx3
      rcases lt'_or hlin hx'x with hlt' | hlt'
      · exact hx2' ((hx1 x' hlt').mp ((hlow x' (lt'_trans hlin hlt' hlt)).mpr hx3'))
      · exact hsx' ((hx1' x hlt').mp hx3)
    · exact hx2 (hhigh x hlt (hr x hx3)).1

/-- The successor of an address in the order is its carry successor. -/
theorem carry_of_succ {s s' : A → Prop} (hs : Pos Dig s) (hs' : Pos Dig s')
    (hle : WMSetLe Le s s') (hne : s ≠ s')
    (hbet : ∀ r, Pos Dig r → WMSetLe Le s r → WMSetLe Le r s' → r = s ∨ r = s') :
    ∃ j, Carry Le Dig j s s' := by
  rcases hle with hle | ⟨x, hx1, hx2, hx3⟩
  · exact absurd (funext fun x => propext (hle x)) hne
  refine ⟨x, hs' x hx3, hx2, hx3, hx1, fun y hy hdy => ⟨?_, ?_⟩⟩
  · by_contra hsy
    let r : A → Prop := fun z => s z ∨ z = y
    have hxy : x ≠ y := fun e => lt'_irrefl hlin x (e ▸ hy)
    have hr : Pos Dig r := fun z hz => hz.elim (hs z) (fun e => e ▸ hdy)
    have h1 : WMSetLe Le s r := Or.inr ⟨y, fun z hz => ⟨Or.inl, fun h => h.elim id
      (fun e => absurd (e ▸ hz) (lt'_irrefl hlin y))⟩, hsy, Or.inr rfl⟩
    have h2 : WMSetLe Le r s' := Or.inr ⟨x, fun z hz => ⟨fun h => h.elim (hx1 z hz).mp
      (fun e => absurd (e ▸ hz) (lt'_asymm hlin hy)), fun h => Or.inl ((hx1 z hz).mpr h)⟩,
      fun h => h.elim hx2 hxy, hx3⟩
    rcases hbet r hr h1 h2 with e | e
    · have : r y := Or.inr rfl
      rw [e] at this; exact hsy this
    · have : s' x := hx3
      rw [← e] at this; exact this.elim hx2 hxy
  · intro hs'y
    let r : A → Prop := fun z => s' z ∧ z ≠ y
    have hxy : x ≠ y := fun e => lt'_irrefl hlin x (e ▸ hy)
    have hr : Pos Dig r := fun z hz => hs' z hz.1
    have h1 : WMSetLe Le s r := Or.inr ⟨x, fun z hz => ⟨fun h => ⟨(hx1 z hz).mp h, fun e =>
      lt'_asymm hlin (e ▸ hz) hy⟩, fun h => (hx1 z hz).mpr h.1⟩, hx2, hx3, hxy⟩
    have h2 : WMSetLe Le r s' := Or.inr ⟨y, fun z hz => ⟨fun h => h.1, fun h => ⟨h, fun e =>
      lt'_irrefl hlin y (e ▸ hz)⟩⟩, fun h => h.2 rfl, hs'y⟩
    rcases hbet r hr h1 h2 with e | e
    · have : r x := ⟨hx3, hxy⟩
      rw [e] at this; exact hx2 this
    · have : s' y := hs'y
      rw [← e] at this; exact this.2 rfl

/-- The predecessor of a nonempty address. -/
theorem exists_pred {s' : A → Prop} (hs' : Pos Dig s') (hne : ∃ x, s' x) :
    ∃ j s, Pos Dig s ∧ Carry Le Dig j s s' := by
  obtain ⟨j, hj, hmax⟩ := exists_max hlin s' hne
  refine ⟨j, fun z => (s' z ∧ z ≠ j) ∨ (Dig z ∧ Lt' Le j z), fun z hz => ?_,
    hs' j hj, ?_, hj, fun y hy => ?_, fun y hy hdy => ?_⟩
  · rcases hz with hz | hz
    · exact hs' z hz.1
    · exact hz.1
  · rintro (h | h)
    · exact h.2 rfl
    · exact lt'_irrefl hlin j h.2
  · have hyj : y ≠ j := fun e => lt'_irrefl hlin j (e ▸ hy)
    constructor
    · rintro (h | h)
      · exact h.1
      · exact absurd h.2 (fun h' => lt'_asymm hlin h' hy)
    · intro h; exact Or.inl ⟨h, hyj⟩
  · refine ⟨Or.inr ⟨hdy, hy⟩, fun h => hy.2 (hmax y h)⟩

end Lin

/-! ### The value of an address -/

section Value

variable (Le Dig)

/-- The weight of a digit: the number of digits less significant than it. -/
noncomputable def pos (d : A) : ℕ := Set.ncard {d' | Dig d' ∧ Lt' Le d d'}

/-- The number of digits. -/
noncomputable def ndig : ℕ := Set.ncard {d | Dig d}

/-- The value of an address. -/
noncomputable def val (s : A → Prop) : ℕ :=
  ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ s d), 2 ^ pos Le Dig d

variable {Le Dig}

variable (hlin : IsLinOrd Le)
include hlin

theorem pos_lt_pos {d d' : A} (hd' : Dig d') (h : Lt' Le d d') : pos Le Dig d' < pos Le Dig d := by
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  rw [Set.ssubset_def]
  refine ⟨fun y hy => ⟨hy.1, lt'_trans hlin h hy.2⟩, fun hsub => ?_⟩
  exact lt'_irrefl hlin d' (hsub ⟨hd', h⟩).2

theorem pos_lt_pos_iff {d j : A} (hd : Dig d) (hj : Dig j) :
    pos Le Dig d < pos Le Dig j ↔ Lt' Le j d := by
  constructor
  · intro h
    by_cases e : d = j
    · subst e; exact absurd h (lt_irrefl _)
    rcases lt'_or hlin e with h' | h'
    · exact absurd (pos_lt_pos hlin hj h') (by omega)
    · exact h'
  · exact pos_lt_pos hlin hd

theorem pos_inj {d d' : A} (hd : Dig d) (hd' : Dig d') (h : pos Le Dig d = pos Le Dig d') :
    d = d' := by
  by_contra e
  rcases lt'_or hlin e with h' | h'
  · exact absurd h (pos_lt_pos hlin hd' h').ne'
  · exact absurd h (pos_lt_pos hlin hd h').ne

theorem pos_lt_ndig {d : A} (hd : Dig d) : pos Le Dig d < ndig Dig := by
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  rw [Set.ssubset_def]
  exact ⟨fun y hy => hy.1, fun hsub => lt'_irrefl hlin d (hsub hd).2⟩

/-- The weights of the digits are exactly the numbers below the number of digits. -/
theorem pos_surj {k : ℕ} (hk : k < ndig Dig) : ∃ d, Dig d ∧ pos Le Dig d = k := by
  by_contra hn
  push Not at hn
  have h1 : ndig Dig ≤ Set.ncard (((Finset.range (ndig Dig)).erase k : Finset ℕ) : Set ℕ) := by
    apply Set.ncard_le_ncard_of_injOn (pos Le Dig) _ _ (Set.toFinite _)
    · intro d hd
      simp only [Finset.coe_erase, Finset.coe_range, Set.mem_diff, Set.mem_Iio,
        Set.mem_singleton_iff]
      exact ⟨pos_lt_ndig hlin hd, hn d hd⟩
    · intro a ha b hb hab
      exact pos_inj hlin ha hb hab
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (by simpa using hk),
    Finset.card_range] at h1
  omega

theorem sum_two_pow_range (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- The digits less significant than `j` weigh `2^(pos j) - 1` together. -/
theorem sum_below {j : A} (hj : Dig j) :
    ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le j d), 2 ^ pos Le Dig d =
      2 ^ pos Le Dig j - 1 := by
  rw [← sum_two_pow_range hlin]
  apply Finset.sum_nbij (pos Le Dig)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simpa using (pos_lt_pos_iff hlin hd.1 hj).mpr hd.2
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    exact pos_inj hlin ha.1 hb.1 hab
  · intro k hk
    simp only [Finset.coe_range, Set.mem_Iio] at hk
    obtain ⟨d, hd, rfl⟩ := pos_surj hlin (lt_trans hk (pos_lt_ndig hlin hj))
    refine ⟨d, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨hd, (pos_lt_pos_iff hlin hd hj).mp hk⟩
  · intro d _; rfl

/-- Splitting a sum over the digits at `j`. -/
theorem sum_split (j : A) (hj : Dig j) (f : A → ℕ) :
    ∑ d ∈ Finset.univ.filter (fun d => Dig d), f d =
      ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le d j), f d + f j +
        ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le j d), f d := by
  have hsplit : Finset.univ.filter (fun d => Dig d) =
      (Finset.univ.filter (fun d => Dig d ∧ Lt' Le d j) ∪ {j}) ∪
        Finset.univ.filter (fun d => Dig d ∧ Lt' Le j d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · intro hd
      by_cases e : d = j
      · exact Or.inl (Or.inr e)
      rcases lt'_or hlin e with h | h
      · exact Or.inl (Or.inl ⟨hd, h⟩)
      · exact Or.inr ⟨hd, h⟩
    · rintro ((h | h) | h)
      · exact h.1
      · exact h ▸ hj
      · exact h.1
  rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
  · simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => lt'_irrefl hlin j h.2
  · rw [Finset.disjoint_left]
    intro d hd hd'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hd hd'
    rcases hd with h | h
    · exact lt'_asymm hlin h.2 hd'.2
    · exact lt'_irrefl hlin j (h ▸ hd'.2)

theorem val_eq_sum (s : A → Prop) :
    val Le Dig s = ∑ d ∈ Finset.univ.filter (fun d => Dig d), if s d then 2 ^ pos Le Dig d else 0 := by
  rw [val, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h1 : Dig d <;> by_cases h2 : s d <;> simp [h1, h2]

/-- The carry successor has the next value. -/
theorem val_carry {j : A} {s s' : A → Prop} (h : Carry Le Dig j s s') :
    val Le Dig s' = val Le Dig s + 1 := by
  obtain ⟨hj, hsj, hs'j, hlow, hhigh⟩ := h
  rw [val_eq_sum hlin, val_eq_sum hlin, sum_split hlin j hj, sum_split hlin j hj]
  have e1 : ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le d j),
      (if s' d then 2 ^ pos Le Dig d else 0) =
      ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le d j),
      (if s d then 2 ^ pos Le Dig d else 0) := by
    apply Finset.sum_congr rfl
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [if_congr (hlow d hd.2).symm rfl rfl]
  have e2 : ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le j d),
      (if s' d then 2 ^ pos Le Dig d else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp [(hhigh d hd.2 hd.1).2]
  have e3 : ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le j d),
      (if s d then 2 ^ pos Le Dig d else 0) = 2 ^ pos Le Dig j - 1 := by
    rw [← sum_below hlin hj]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp [(hhigh d hd.2 hd.1).1]
  rw [e1, e2, e3, if_pos hs'j, if_neg hsj]
  have : 1 ≤ 2 ^ pos Le Dig j := Nat.one_le_two_pow
  omega

theorem val_empty : val Le Dig (fun _ => False) = 0 := by
  simp [val]

theorem val_full : val Le Dig Dig = 2 ^ ndig Dig - 1 := by
  rw [← sum_two_pow_range hlin, val]
  apply Finset.sum_nbij (pos Le Dig)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simpa using pos_lt_ndig hlin hd.1
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    exact pos_inj hlin ha.1 hb.1 hab
  · intro k hk
    simp only [Finset.coe_range, Set.mem_Iio] at hk
    obtain ⟨d, hd, rfl⟩ := pos_surj hlin hk
    exact ⟨d, by simp [hd], rfl⟩
  · intro d _; rfl

theorem val_le_full (s : A → Prop) : val Le Dig s ≤ 2 ^ ndig Dig - 1 := by
  rw [← val_full hlin, val_eq_sum hlin, val_eq_sum hlin]
  apply Finset.sum_le_sum
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  split_ifs <;> simp_all

/-- Different addresses have different values. -/
theorem val_inj {s t : A → Prop} (hs : Pos Dig s) (ht : Pos Dig t)
    (h : val Le Dig s = val Le Dig t) : s = t := by
  by_contra hne
  have hne' : ∃ x, ¬(s x ↔ t x) := by
    by_contra hc
    push Not at hc
    exact hne (funext fun x => propext (hc x))
  obtain ⟨x, hx, hb⟩ := first_diff hlin hne'
  have hdx : Dig x := by
    by_cases h1 : s x
    · exact hs x h1
    · exact ht x (by tauto)
  have key : ∀ u v : A → Prop, (∀ y, Lt' Le y x → (u y ↔ v y)) → u x → ¬v x →
      val Le Dig v < val Le Dig u := by
    intro u v huv hu hv
    rw [val_eq_sum hlin, val_eq_sum hlin, sum_split hlin x hdx, sum_split hlin x hdx]
    have e1 : ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le d x),
        (if v d then 2 ^ pos Le Dig d else 0) =
        ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le d x),
        (if u d then 2 ^ pos Le Dig d else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [if_congr (huv d hd.2).symm rfl rfl]
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => Dig d ∧ Lt' Le x d),
        (if v d then 2 ^ pos Le Dig d else 0) ≤ 2 ^ pos Le Dig x - 1 := by
      rw [← sum_below hlin hdx]
      apply Finset.sum_le_sum
      intro d _
      split_ifs <;> simp
    rw [e1, if_pos hu, if_neg hv]
    have : 1 ≤ 2 ^ pos Le Dig x := Nat.one_le_two_pow
    omega
  by_cases h1 : s x
  · have h2 : ¬t x := fun h2 => hx ⟨fun _ => h2, fun _ => h1⟩
    exact absurd h (key s t hb h1 h2).ne'
  · have h2 : t x := by tauto
    exact absurd h (key t s (fun y hy => (hb y hy).symm) h2 h1).ne

end Value

end Grid
