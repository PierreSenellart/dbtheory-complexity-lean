import DescriptiveComplexity.Problems.Wide.Corridor
import DescriptiveComplexity.Problems.Wide.Increment

/-!
# Facts about wide corridors

The columns of a wide corridor are the subsets of the digits, ordered as binary numbers.
This file lists them in increasing order (`Wd.cols`) and characterizes the least and
greatest columns, the successor relation, and the binary increment.
-/

set_option linter.unusedSectionVars false

namespace Wd

open DescriptiveComplexity FirstOrder Language

/-! ### Sorted lists -/

theorem exists_sorted {β : Type} [Finite β] {R : β → β → Prop} (h : IsLinOrd R) (P : β → Prop) :
    ∃ l : List β, l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧ l.Pairwise R := by
  classical
  letI : LinearOrder β := h.toLinearOrder
  have : Fintype β := Fintype.ofFinite β
  let fs : Finset β := Finset.univ.filter P
  refine ⟨fs.sort (fun a b => a ≤ b), Finset.sort_nodup _ _, fun x => ?_,
    Finset.pairwise_sort fs (fun a b => a ≤ b)⟩
  rw [Finset.mem_sort]
  simp [fs]

theorem sorted_le_iff {β : Type} {R : β → β → Prop} (h : IsLinOrd R) {l : List β}
    (hnd : l.Nodup) (hs : l.Pairwise R) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    R l[i] l[j] ↔ i ≤ j := by
  constructor
  · intro hr
    by_contra hc
    have hji : j < i := by omega
    have h2 : R l[j] l[i] := List.pairwise_iff_getElem.mp hs j i hj hi hji
    have := h.2.2.1 _ _ hr h2
    exact absurd ((List.Nodup.getElem_inj_iff hnd).mp this) (by omega)
  · intro hij
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · exact List.pairwise_iff_getElem.mp hs i j hi hj hlt
    · exact h.1 _

variable {A : Type} [Language.wtile.Structure A] [Finite A]

/-! ### The order of a wide tiling -/

theorem isLinOrd_wtpLe' (h : IsLinOrd (WTLe (A := A))) : IsLinOrd (wtpLe (A := A)) := by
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

theorem wellFormed_iff : (wideTileData A).WellFormed ↔ IsLinOrd (WTLe (A := A)) := by
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun a => h.1 (Sum.inr a), fun a b c h1 h2 => h.2.1 (Sum.inr a) (Sum.inr b) (Sum.inr c)
      h1 h2, fun a b h1 h2 => Sum.inr_injective (h.2.2.1 (Sum.inr a) (Sum.inr b) h1 h2),
      fun a b => h.2.2.2 (Sum.inr a) (Sum.inr b)⟩
  · intro h
    exact ⟨isLinOrd_wtpLe' h, ⟨Sum.inl fun _ => False, fun _ hc => hc.elim⟩⟩

/-! ### Columns -/

/-- A column: a subset of the digits. -/
def IsPos (s : A → Prop) : Prop := ∀ x, s x → WTDig x

/-- The strict order on elements. -/
def Lt (x y : A) : Prop := WTLe x y ∧ x ≠ y

theorem wtLt_iff (hlin : IsLinOrd (WTLe (A := A))) (x y : A) :
    (WTLe x y ∧ ¬WTLe y x) ↔ Lt x y := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun he => h2 (he ▸ hlin.1 x)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 (hlin.2.2.1 _ _ h1 h3)⟩

open Classical in
/-- The columns, in increasing order. -/
noncomputable def cols : List (A → Prop) :=
  if h : ∃ l : List (A → Prop), l.Nodup ∧ (∀ x, x ∈ l ↔ IsPos x) ∧ l.Pairwise (WMSetLe WTLe)
  then h.choose else []

section Lin

variable (hlin : IsLinOrd (WTLe (A := A)))
include hlin

theorem cols_spec : (cols (A := A)).Nodup ∧ (∀ x, x ∈ cols (A := A) ↔ IsPos x) ∧
    (cols (A := A)).Pairwise (WMSetLe WTLe) := by
  have h := exists_sorted (isLinOrd_wmSetLe hlin) (IsPos (A := A))
  unfold cols
  rw [dif_pos h]
  exact h.choose_spec

theorem cols_nodup : (cols (A := A)).Nodup := (cols_spec hlin).1

theorem mem_cols (s : A → Prop) : s ∈ cols (A := A) ↔ IsPos s := (cols_spec hlin).2.1 s

theorem cols_le_iff {i j : ℕ} (hi : i < (cols (A := A)).length) (hj : j < (cols (A := A)).length) :
    WMSetLe WTLe (cols (A := A))[i] (cols (A := A))[j] ↔ i ≤ j :=
  sorted_le_iff (isLinOrd_wmSetLe hlin) (cols_nodup hlin) (cols_spec hlin).2.2 hi hj

theorem cols_isPos (i : ℕ) (hi : i < (cols (A := A)).length) : IsPos (cols (A := A))[i] :=
  (mem_cols hlin _).mp (List.getElem_mem hi)

theorem exists_idx {s : A → Prop} (hs : IsPos s) : ∃ i, ∃ hi : i < (cols (A := A)).length,
    (cols (A := A))[i] = s := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((mem_cols hlin s).mpr hs)
  exact ⟨i, hi, he⟩

theorem cols_inj {i j : ℕ} (hi : i < (cols (A := A)).length) (hj : j < (cols (A := A)).length)
    (h : (cols (A := A))[i] = (cols (A := A))[j]) : i = j :=
  (List.Nodup.getElem_inj_iff (cols_nodup hlin)).mp h

theorem W_pos : 0 < (cols (A := A)).length := by
  obtain ⟨i, hi, -⟩ := exists_idx hlin (s := fun _ => False) (fun _ h => h.elim)
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) hi

theorem wmSetLe_D {s : A → Prop} (hs : IsPos s) : WMSetLe WTLe s (fun x => WTDig x) := by
  by_cases h : ∀ x, s x ↔ WTDig x
  · exact Or.inl h
  · obtain ⟨x, hx⟩ := not_forall.mp h
    obtain ⟨x, hx, hmin⟩ := exists_least hlin (P := fun x => ¬(s x ↔ WTDig x)) ⟨x, hx⟩
    have hx' : ¬s x ∧ WTDig x := by
      by_cases h1 : s x
      · exact absurd ⟨fun _ => hs x h1, fun _ => h1⟩ hx
      · exact ⟨h1, by_contra fun h2 => hx ⟨fun h => absurd h h1, fun h => absurd h h2⟩⟩
    refine Or.inr ⟨x, fun y hy => ?_, hx'.1, hx'.2⟩
    by_contra hc
    exact hy.2 (hmin y hc)

theorem cols_zero : (cols (A := A))[0]'(W_pos hlin) = fun _ => False := by
  obtain ⟨i, hi, he⟩ := exists_idx hlin (s := fun _ => False) (fun _ h => h.elim)
  have h1 := (cols_le_iff hlin (W_pos hlin) hi).mpr (Nat.zero_le i)
  rw [he] at h1
  have h2 := wmSetLe_of_empty hlin (fun _ h => h) ((cols (A := A))[0]'(W_pos hlin))
  exact (isLinOrd_wmSetLe hlin).2.2.1 _ _ h1 h2

theorem cols_last : (cols (A := A))[(cols (A := A)).length - 1]'(by have := W_pos hlin; omega) =
    fun x => WTDig x := by
  obtain ⟨i, hi, he⟩ := exists_idx hlin (s := fun x => WTDig x) (fun _ h => h)
  have h1 := (cols_le_iff hlin (i := i) (j := (cols (A := A)).length - 1) hi
    (by have := W_pos hlin; omega)).mpr (by omega)
  rw [he] at h1
  have h2 := wmSetLe_D hlin (cols_isPos hlin ((cols (A := A)).length - 1) (by have := W_pos hlin; omega))
  exact (isLinOrd_wmSetLe hlin).2.2.1 _ _ h2 h1

/-! ### Extremal columns and successors -/

theorem posn_iff (x : WPoint A) : (wideTileData A).Posn x ↔ ∃ s, x = Sum.inl s ∧ IsPos s := by
  rcases x with s | x
  · exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨t, ht, h⟩ => by cases ht; exact h⟩
  · exact ⟨fun h => h.elim, fun ⟨t, ht, _⟩ => by cases ht⟩

theorem posn_iff_cols (x : WPoint A) :
    (wideTileData A).Posn x ↔ ∃ i, ∃ hi : i < (cols (A := A)).length, x = Sum.inl (cols (A := A))[i] := by
  rw [posn_iff hlin]
  constructor
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨i, hi, rfl⟩ := exists_idx hlin hs
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, rfl, cols_isPos hlin i hi⟩

theorem le_cols (i j : ℕ) (hi : i < (cols (A := A)).length) (hj : j < (cols (A := A)).length) :
    (wideTileData A).Le (Sum.inl (cols (A := A))[i]) (Sum.inl (cols (A := A))[j]) ↔ i ≤ j :=
  cols_le_iff hlin hi hj

theorem minPos_iff (x : WPoint A) :
    MinPos (wideTileData A).Le (wideTileData A).Posn x ↔
      x = Sum.inl ((cols (A := A))[0]'(W_pos hlin)) := by
  constructor
  · rintro ⟨hx, hmin⟩
    obtain ⟨i, hi, rfl⟩ := (posn_iff_cols hlin x).mp hx
    have := (le_cols hlin i 0 hi (W_pos hlin)).mp
      (hmin _ ((posn_iff_cols hlin _).mpr ⟨0, W_pos hlin, rfl⟩))
    have : i = 0 := by omega
    subst this
    rfl
  · rintro rfl
    refine ⟨(posn_iff_cols hlin _).mpr ⟨0, W_pos hlin, rfl⟩, fun q hq => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (posn_iff_cols hlin q).mp hq
    exact (le_cols hlin 0 j (W_pos hlin) hj).mpr (Nat.zero_le j)

theorem maxPos_iff (x : WPoint A) :
    MaxPos (wideTileData A).Le (wideTileData A).Posn x ↔
      x = Sum.inl ((cols (A := A))[(cols (A := A)).length - 1]'(by have := W_pos hlin; omega)) := by
  have hW := W_pos hlin
  constructor
  · rintro ⟨hx, hmax⟩
    obtain ⟨i, hi, rfl⟩ := (posn_iff_cols hlin x).mp hx
    have := (le_cols hlin _ i (by omega) hi).mp
      (hmax _ ((posn_iff_cols hlin _).mpr ⟨(cols (A := A)).length - 1, by omega, rfl⟩))
    have : i = (cols (A := A)).length - 1 := by omega
    subst this
    rfl
  · rintro rfl
    refine ⟨(posn_iff_cols hlin _).mpr ⟨_, by omega, rfl⟩, fun q hq => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (posn_iff_cols hlin q).mp hq
    exact (le_cols hlin j _ hj (by omega)).mpr (by omega)

theorem succPos_iff (x x' : WPoint A) :
    SuccPos (wideTileData A).Le (wideTileData A).Posn x x' ↔
      ∃ i, ∃ hi : i + 1 < (cols (A := A)).length, x = Sum.inl ((cols (A := A))[i]'(by omega)) ∧
        x' = Sum.inl (cols (A := A))[i + 1] := by
  constructor
  · rintro ⟨hx, hx', hle, hne, hbet⟩
    obtain ⟨i, hi, rfl⟩ := (posn_iff_cols hlin x).mp hx
    obtain ⟨j, hj, rfl⟩ := (posn_iff_cols hlin x').mp hx'
    have hij := (le_cols hlin i j hi hj).mp hle
    have hij' : i ≠ j := fun h => hne (by subst h; rfl)
    have hj1 : j = i + 1 := by
      by_contra hc
      have h1 : i + 1 < (cols (A := A)).length := by omega
      rcases hbet _ ((posn_iff_cols hlin _).mpr ⟨i + 1, h1, rfl⟩)
          ((le_cols hlin i (i + 1) hi h1).mpr (by omega))
          ((le_cols hlin (i + 1) j h1 hj).mpr (by omega)) with h | h
      · have := cols_inj hlin h1 hi (Sum.inl_injective h)
        omega
      · have := cols_inj hlin h1 hj (Sum.inl_injective h)
        omega
    subst hj1
    exact ⟨i, hj, rfl, rfl⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    refine ⟨(posn_iff_cols hlin _).mpr ⟨i, by omega, rfl⟩,
      (posn_iff_cols hlin _).mpr ⟨i + 1, hi, rfl⟩,
      (le_cols hlin i (i + 1) (by omega) hi).mpr (by omega), fun h => ?_, fun r hr h1 h2 => ?_⟩
    · have := cols_inj hlin (by omega) hi (Sum.inl_injective h)
      omega
    · obtain ⟨j, hj, rfl⟩ := (posn_iff_cols hlin r).mp hr
      have a1 := (le_cols hlin i j (by omega) hj).mp h1
      have a2 := (le_cols hlin j (i + 1) hj hi).mp h2
      rcases Nat.lt_or_ge j (i + 1) with h | h
      · left
        have : j = i := by omega
        subst this
        rfl
      · right
        have : j = i + 1 := by omega
        subst this
        rfl

/-! ### The binary increment -/

/-- All digits less significant than `d` (those above it in the order) are in `s`. -/
def carry (s : A → Prop) (d : A) : Prop := ∀ e, WTDig e → Lt d e → s e

/-- The bits of `t` are those of `s` plus one. -/
def IncrBits (s t : A → Prop) : Prop := ∀ d, WTDig d → (t d ↔ (s d ↔ ¬carry s d))

theorem incrBits_cols (i : ℕ) (hi : i + 1 < (cols (A := A)).length) :
    IncrBits ((cols (A := A))[i]'(by omega)) (cols (A := A))[i + 1] := by
  set s := (cols (A := A))[i]'(by omega) with hs_def
  set s' := (cols (A := A))[i + 1] with hs'_def
  have hspos : IsPos s := cols_isPos hlin i (by omega)
  have hs'pos : IsPos s' := cols_isPos hlin (i + 1) hi
  have hlt : WMSetLe WTLe s s' := (cols_le_iff hlin (by omega) hi).mpr (by omega)
  have hne : s ≠ s' := fun h => by
    have := cols_inj hlin (by omega) hi h
    omega
  -- `s` is not the full column
  have hnotD : ∃ u, WTDig u ∧ ¬s u := by
    by_contra hc
    push_neg at hc
    have h1 := wmSetLe_D hlin hs'pos
    have hsD : s = fun x => WTDig x := funext fun x => propext ⟨hspos x, hc x⟩
    rw [← hsD] at h1
    exact hne ((isLinOrd_wmSetLe hlin).2.2.1 _ _ hlt h1)
  obtain ⟨u, ⟨hud, hus⟩, humax⟩ := exists_greatest hlin hnotD
  have habove : ∀ v, WTDig v → Lt u v → s v := by
    intro v hv huv
    by_contra hc
    exact huv.2 (hlin.2.2.1 _ _ huv.1 (humax v ⟨hv, hc⟩))
  -- the increment
  let t : A → Prop := fun v => v = u ∨ (s v ∧ ¬Lt u v)
  have htpos : IsPos t := by
    rintro v (rfl | ⟨hv, -⟩)
    · exact hud
    · exact hspos v hv
  obtain ⟨e, he, hte⟩ := exists_idx hlin htpos
  have hst : WMSetLe WTLe s t := by
    refine Or.inr ⟨u, fun y hy => ?_, hus, Or.inl rfl⟩
    rw [wtLt_iff hlin] at hy
    have hyu : y ≠ u := hy.2
    have : ¬Lt u y := fun h => hy.2 (hlin.2.2.1 _ _ hy.1 h.1)
    simp only [t, hyu, false_or, this, not_false_eq_true, and_true]
  have hce : i < e := by
    have := (cols_le_iff hlin (by omega) he).mp (hte ▸ hst)
    rcases Nat.lt_or_eq_of_le this with h | h
    · exact h
    · exfalso
      subst h
      have : t u := Or.inl rfl
      rw [← hte] at this
      exact hus this
  have hs't : WMSetLe WTLe s' t := by
    rw [← hte]
    exact (cols_le_iff hlin hi he).mpr (by omega)
  -- the successor is the increment
  have key : ∀ v, s' v ↔ t v := by
    rcases hlt with hag | ⟨x, hbx, hsx, hs'x⟩
    · exact absurd (funext fun v => propext (hag v)) hne
    have hxd : WTDig x := hs'pos x hs'x
    rcases hs't with hag | ⟨z, hbz, hs'z, htz⟩
    · exact hag
    exfalso
    -- compare `x` and `u`
    rcases hlin.2.2.2 x u with hxu | hux
    · by_cases hxu' : x = u
      · subst hxu'
        -- `z` vs `x`
        rcases hlin.2.2.2 z x with hzx | hxz
        · by_cases hzx' : z = x
          · subst hzx'
            exact hs'z hs'x
          · have hzlt : WTLe z x ∧ ¬WTLe x z := (wtLt_iff hlin z x).mpr ⟨hzx, hzx'⟩
            have h1 := hbx z hzlt
            rcases htz with rfl | ⟨htz, -⟩
            · exact hzx' rfl
            · exact hs'z (h1.mp htz)
        · by_cases hxz' : x = z
          · subst hxz'
            exact hs'z hs'x
          · rcases htz with rfl | ⟨-, htz⟩
            · exact hxz' rfl
            · exact htz ⟨hxz, hxz'⟩
      · -- `x` strictly below `u`: then `t x` is `s x`, false
        have hxlt : Lt x u := ⟨hxu, hxu'⟩
        have htx : ¬t x := by
          rintro (h | ⟨h, -⟩)
          · exact hxu' h
          · exact hsx h
        rcases hlin.2.2.2 z x with hzx | hxz
        · by_cases hzx' : z = x
          · subst hzx'
            exact htx htz
          · have hzlt : WTLe z x ∧ ¬WTLe x z := (wtLt_iff hlin z x).mpr ⟨hzx, hzx'⟩
            have h1 := hbx z hzlt
            have hzu : Lt z u := ⟨hlin.2.1 _ _ _ hzx hxu, fun h => by
              subst h; exact hzx' (hlin.2.2.1 _ _ hzx hxu)⟩
            rcases htz with rfl | ⟨htz, -⟩
            · exact hzu.2 rfl
            · exact hs'z (h1.mp htz)
        · by_cases hxz' : x = z
          · subst hxz'
            exact htx htz
          · have hxlt' : WTLe x z ∧ ¬WTLe z x := (wtLt_iff hlin x z).mpr ⟨hxz, hxz'⟩
            exact htx ((hbz x hxlt').mp hs'x)
    · by_cases hux' : u = x
      · subst hux'
        rcases hlin.2.2.2 z u with hzu | huz
        · by_cases hzu' : z = u
          · subst hzu'
            exact hs'z hs'x
          · have hzlt := (wtLt_iff hlin z u).mpr ⟨hzu, hzu'⟩
            have h1 := hbx z hzlt
            rcases htz with rfl | ⟨htz, -⟩
            · exact hzu' rfl
            · exact hs'z (h1.mp htz)
        · by_cases huz' : u = z
          · subst huz'
            exact hs'z hs'x
          · rcases htz with rfl | ⟨-, htz⟩
            · exact huz' rfl
            · exact htz ⟨huz, huz'⟩
      · exact hsx (habove x hxd ⟨hux, hux'⟩)
  -- the bits of the increment
  intro d hd
  rw [key d]
  rcases hlin.2.2.2 d u with hdu | hud'
  · by_cases hdu' : d = u
    · subst hdu'
      have hc : carry s d := fun e he hde => habove e he hde
      simp only [t, true_or, true_iff]
      exact ⟨fun h => absurd h hus, fun h => absurd hc h⟩
    · have hnc : ¬carry s d := fun hc => hus (hc u hud ⟨hdu, hdu'⟩)
      have : ¬Lt u d := fun h => hdu' (hlin.2.2.1 _ _ hdu h.1)
      simp only [t, hdu', false_or, this, not_false_eq_true, and_true]
      exact ⟨fun h => ⟨fun _ => hnc, fun _ => h⟩, fun h => h.2 hnc⟩
  · by_cases hud'' : u = d
    · subst hud''
      have hc : carry s u := fun e he hde => habove e he hde
      simp only [t, true_or, true_iff]
      exact ⟨fun h => absurd h hus, fun h => absurd hc h⟩
    · have hsd : s d := habove d hd ⟨hud', hud''⟩
      have hc : carry s d := fun e he hde =>
        habove e he ⟨hlin.2.1 _ _ _ hud' hde.1, fun h => by
          subst h; exact hde.2 (hlin.2.2.1 _ _ hde.1 hud')⟩
      have hdu : d ≠ u := fun h => hud'' h.symm
      simp only [t, hdu, false_or]
      constructor
      · rintro ⟨-, h⟩
        exact absurd ⟨hud', hud''⟩ h
      · intro h
        exact absurd hc (h.mp hsd)

end Lin

end Wd
