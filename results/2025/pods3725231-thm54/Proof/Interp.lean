import Mathlib

/-!
# Periodic strictly increasing interpolation

`IsPhi φ`: `φ : ℚ → ℚ` is strictly increasing, commutes with `+ 1` and fixes
`0`. Any strictly increasing map between finite subsets of `[0, 1)` fixing `0`
extends to such a `φ` (`exists_phi`), by piecewise-linear interpolation on
`[0, 1)` extended periodically.
-/

namespace Proof

/-- A strictly increasing map of `ℚ` commuting with the unit translation and
fixing `0`. -/
structure IsPhi (φ : ℚ → ℚ) : Prop where
  mono : StrictMono φ
  shift : ∀ x, φ (x + 1) = φ x + 1
  zero : φ 0 = 0

namespace IsPhi

variable {φ ψ : ℚ → ℚ}

theorem add_nat (hφ : IsPhi φ) (x : ℚ) : ∀ n : ℕ, φ (x + n) = φ x + n
  | 0 => by simp
  | n + 1 => by
    have := hφ.shift (x + n)
    push_cast
    rw [← add_assoc, this, add_nat hφ x n]; ring

theorem add_int (hφ : IsPhi φ) (x : ℚ) (k : ℤ) : φ (x + k) = φ x + k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hφ.add_nat x n
  · have := hφ.add_nat (x - n) n
    have e : x - n + n = x := by ring
    rw [e] at this
    push_cast
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    linarith

theorem int (hφ : IsPhi φ) (k : ℤ) : φ k = k := by
  have := hφ.add_int 0 k
  simpa [hφ.zero] using this

theorem natc (hφ : IsPhi φ) (n : ℕ) : φ n = n := by
  have := hφ.int n
  exact_mod_cast this

theorem comp (hφ : IsPhi φ) (hψ : IsPhi ψ) : IsPhi (ψ ∘ φ) :=
  ⟨hψ.mono.comp hφ.mono, fun x => by simp [hφ.shift, hψ.shift], by simp [hφ.zero, hψ.zero]⟩

/-- The conjugate by a translation, renormalized at `0`. -/
theorem conj (hφ : IsPhi φ) (s : ℚ) : IsPhi (fun x => φ (x - s) - φ (-s)) := by
  refine ⟨fun x y hxy => ?_, fun x => ?_, by simp⟩
  · have := hφ.mono (show x - s < y - s by linarith)
    linarith
  · rw [show x + 1 - s = (x - s) + 1 by ring, hφ.shift]; ring

theorem id : IsPhi (fun x => x) := ⟨strictMono_id, fun _ => rfl, rfl⟩

theorem fract_lt (hφ : IsPhi φ) (x : ℚ) : 0 ≤ φ (Int.fract x) ∧ φ (Int.fract x) < 1 := by
  constructor
  · have := hφ.mono.monotone (Int.fract_nonneg x)
    rwa [hφ.zero] at this
  · have := hφ.mono (Int.fract_lt_one x)
    have h1 : φ 1 = 1 := by simpa using hφ.natc 1
    rwa [h1] at this

theorem floor_add (hφ : IsPhi φ) (x : ℚ) : φ x = ⌊x⌋ + φ (Int.fract x) := by
  conv_lhs => rw [← Int.floor_add_fract x, add_comm]
  rw [hφ.add_int]; ring

theorem floor_eq (hφ : IsPhi φ) (x : ℚ) : ⌊φ x⌋ = ⌊x⌋ := by
  rw [hφ.floor_add, Int.floor_eq_iff]
  have := hφ.fract_lt x
  constructor <;> push_cast <;> linarith

theorem fract_eq (hφ : IsPhi φ) (x : ℚ) : Int.fract (φ x) = φ (Int.fract x) := by
  rw [Int.fract, hφ.floor_eq, hφ.floor_add]; ring

end IsPhi

/-! ### Interpolation -/

section Interp

variable (X : Finset ℚ) (g : ℚ → ℚ)

/-- The largest point of `X` below `x`. -/
noncomputable def loP (h0 : (0 : ℚ) ∈ X) (x : ℚ) (hx : 0 ≤ x) : ℚ :=
  (X.filter (· ≤ x)).max' ⟨0, by simp [h0, hx]⟩

/-- The smallest point of `X ∪ {1}` above `x`. -/
noncomputable def hiP (x : ℚ) : ℚ :=
  (insert 1 (X.filter (x < ·))).min' ⟨1, by simp⟩

/-- `g` extended by `g 1 = 1`. -/
noncomputable def g1 (x : ℚ) : ℚ := if x = 1 then 1 else g x

variable {X g}

theorem loP_mem (h0 : (0 : ℚ) ∈ X) {x : ℚ} (hx : 0 ≤ x) :
    loP X h0 x hx ∈ X ∧ loP X h0 x hx ≤ x := by
  have := Finset.max'_mem (X.filter (· ≤ x)) ⟨0, by simp [h0, hx]⟩
  simpa [loP] using this

theorem le_loP (h0 : (0 : ℚ) ∈ X) {x : ℚ} (hx : 0 ≤ x) {y : ℚ} (hy : y ∈ X) (hyx : y ≤ x) :
    y ≤ loP X h0 x hx :=
  Finset.le_max' _ y (by simp [hy, hyx])

theorem hiP_mem (x : ℚ) : (hiP X x = 1 ∨ hiP X x ∈ X) ∧ x < hiP X x ∨ hiP X x = 1 := by
  have := Finset.min'_mem (insert 1 (X.filter (x < ·))) ⟨1, by simp⟩
  simp only [hiP] at this ⊢
  rcases Finset.mem_insert.mp this with h | h
  · exact Or.inr h
  · exact Or.inl ⟨Or.inr (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩

theorem hiP_le (x : ℚ) {y : ℚ} (hy : y ∈ X) (hxy : x < y) : hiP X x ≤ y :=
  Finset.min'_le _ y (by simp [hy, hxy])

theorem hiP_le_one (x : ℚ) : hiP X x ≤ 1 := Finset.min'_le _ 1 (by simp)

theorem lt_hiP (hX : ∀ y ∈ X, y < 1) {x : ℚ} (hx1 : x < 1) : x < hiP X x := by
  have := Finset.min'_mem (insert 1 (X.filter (x < ·))) ⟨1, by simp⟩
  simp only [hiP] at this ⊢
  rcases Finset.mem_insert.mp this with h | h
  · rw [h]; exact hx1
  · exact (Finset.mem_filter.mp h).2

/-- The interpolating map on `[0, 1)`. -/
noncomputable def phi0 (h0 : (0 : ℚ) ∈ X) (x : ℚ) : ℚ :=
  if hx : 0 ≤ x then
    g1 g (loP X h0 x hx) + (x - loP X h0 x hx) * (g1 g (hiP X x) - g1 g (loP X h0 x hx)) /
      (hiP X x - loP X h0 x hx)
  else 0

variable (hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1) (hg : ∀ x ∈ X, 0 ≤ g x ∧ g x < 1)
  (hmono : ∀ x ∈ X, ∀ y ∈ X, x < y → g x < g y)

include hX hg hmono in
/-- `g1 g` is strictly increasing on `X ∪ {1}`. -/
theorem g1_mono {x y : ℚ} (hx : x ∈ X ∨ x = 1) (hy : y ∈ X ∨ y = 1) (hxy : x < y) :
    g1 g x < g1 g y := by
  rcases hx with hx | rfl
  · have hx1 : x ≠ 1 := (hX x hx).2.ne
    rcases hy with hy | rfl
    · have hy1 : y ≠ 1 := (hX y hy).2.ne
      simp only [g1, hx1, hy1, if_false]; exact hmono x hx y hy hxy
    · simp only [g1, hx1, if_false, if_true]; exact (hg x hx).2
  · rcases hy with hy | rfl
    · exact absurd hxy (not_lt.mpr (hX y hy).2.le)
    · exact absurd hxy (lt_irrefl _)

include hX hg hmono in
theorem phi0_bounds (h0 : (0 : ℚ) ∈ X) {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) :
    g1 g (loP X h0 x hx) ≤ phi0 h0 (g := g) x ∧ phi0 h0 (g := g) x < g1 g (hiP X x) := by
  obtain ⟨hlm, hlx⟩ := loP_mem h0 hx
  have hxh := lt_hiP (fun y hy => (hX y hy).2) hx1 (X := X)
  have hlh : loP X h0 x hx < hiP X x := lt_of_le_of_lt hlx hxh
  have hhm : hiP X x ∈ X ∨ hiP X x = 1 := by
    rcases hiP_mem (X := X) x with ⟨h1 | h1, -⟩ | h1
    · exact Or.inr h1
    · exact Or.inl h1
    · exact Or.inr h1
  have hgl := g1_mono hX hg hmono (Or.inl hlm) hhm hlh
  have hpos : 0 < hiP X x - loP X h0 x hx := by linarith
  simp only [phi0, hx, dif_pos]
  constructor
  · have : 0 ≤ (x - loP X h0 x hx) * (g1 g (hiP X x) - g1 g (loP X h0 x hx)) /
        (hiP X x - loP X h0 x hx) := by
      apply div_nonneg _ hpos.le
      apply mul_nonneg <;> linarith
    linarith
  · rw [← sub_pos]
    have : (x - loP X h0 x hx) / (hiP X x - loP X h0 x hx) < 1 := by
      rw [div_lt_one hpos]; linarith
    have e : g1 g (hiP X x) - (g1 g (loP X h0 x hx) + (x - loP X h0 x hx) *
        (g1 g (hiP X x) - g1 g (loP X h0 x hx)) / (hiP X x - loP X h0 x hx)) =
        (g1 g (hiP X x) - g1 g (loP X h0 x hx)) *
        (1 - (x - loP X h0 x hx) / (hiP X x - loP X h0 x hx)) := by
      field_simp; ring
    rw [e]
    apply mul_pos <;> linarith

include hX hg hmono in
theorem phi0_mono (h0 : (0 : ℚ) ∈ X) {x y : ℚ} (hx : 0 ≤ x) (hy1 : y < 1) (hxy : x < y) :
    phi0 h0 (g := g) x < phi0 h0 (g := g) y := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have hx1 : x < 1 := hxy.trans hy1
  obtain ⟨hlm, hlx⟩ := loP_mem h0 hx
  obtain ⟨hlmy, hlxy⟩ := loP_mem h0 hy
  have hle : loP X h0 x hx ≤ loP X h0 y hy := le_loP h0 hy hlm (hlx.trans hxy.le)
  rcases lt_or_eq_of_le hle with hlt | heq
  · -- different pieces
    have hgt : x < loP X h0 y hy := by
      by_contra hc
      exact absurd (le_loP h0 hx hlmy (not_lt.mp hc)) (not_le.mpr hlt)
    have hhl : hiP X x ≤ loP X h0 y hy := hiP_le x hlmy hgt
    have b1 := (phi0_bounds hX hg hmono h0 hx hx1).2
    have b2 := (phi0_bounds hX hg hmono h0 hy hy1).1
    have hhm : hiP X x ∈ X ∨ hiP X x = 1 := by
      rcases hiP_mem (X := X) x with ⟨h1 | h1, -⟩ | h1
      · exact Or.inr h1
      · exact Or.inl h1
      · exact Or.inr h1
    have : g1 g (hiP X x) ≤ g1 g (loP X h0 y hy) := by
      rcases lt_or_eq_of_le hhl with h1 | h1
      · exact (g1_mono hX hg hmono hhm (Or.inl hlmy) h1).le
      · rw [h1]
    linarith
  · -- same piece
    have hh : hiP X x = hiP X y := by
      apply le_antisymm
      · by_contra hc
        push_neg at hc
        have hmem : hiP X y ∈ X ∨ hiP X y = 1 := by
          rcases hiP_mem (X := X) y with ⟨h1 | h1, -⟩ | h1
          · exact Or.inr h1
          · exact Or.inl h1
          · exact Or.inr h1
        rcases hmem with hm | hm
        · have := hiP_le x hm (hxy.trans (lt_hiP (fun z hz => (hX z hz).2) hy1))
          linarith
        · have := hiP_le_one (X := X) x
          linarith
      · rcases hiP_mem (X := X) x with ⟨h1 | h1, h2⟩ | h1
        · rw [h1]; exact hiP_le_one y
        · by_contra hc
          push_neg at hc
          by_cases hle : hiP X x ≤ y
          · have := le_loP h0 hy h1 hle
            rw [← heq] at this
            linarith [(loP_mem h0 hx (X := X)).2]
          · exact absurd (hiP_le y h1 (not_le.mp hle)) (not_le.mpr hc)
        · rw [h1]; exact hiP_le_one y
    have hxh := lt_hiP (fun y hy => (hX y hy).2) hx1 (X := X)
    have hlh : loP X h0 x hx < hiP X x := lt_of_le_of_lt hlx hxh
    have hhm : hiP X x ∈ X ∨ hiP X x = 1 := by
      rcases hiP_mem (X := X) x with ⟨h1 | h1, -⟩ | h1
      · exact Or.inr h1
      · exact Or.inl h1
      · exact Or.inr h1
    have hgl := g1_mono hX hg hmono (Or.inl hlm) hhm hlh
    have hpos : 0 < hiP X x - loP X h0 x hx := by linarith
    simp only [phi0, hx, hy, dif_pos]
    rw [← heq, ← hh]
    have : (x - loP X h0 x hx) * (g1 g (hiP X x) - g1 g (loP X h0 x hx)) <
        (y - loP X h0 x hx) * (g1 g (hiP X x) - g1 g (loP X h0 x hx)) := by
      apply mul_lt_mul_of_pos_right _ (by linarith); linarith
    have := div_lt_div_of_pos_right this hpos
    linarith

include hX in
theorem phi0_at (h0 : (0 : ℚ) ∈ X) {x : ℚ} (hxX : x ∈ X) : phi0 h0 (g := g) x = g x := by
  have hx := (hX x hxX).1
  have hl : loP X h0 x hx = x := le_antisymm (loP_mem h0 hx).2 (le_loP h0 hx hxX le_rfl)
  simp only [phi0, hx, dif_pos, hl, sub_self, zero_mul, zero_div, add_zero]
  simp [g1, (hX x hxX).2.ne]

include hX hg hmono in
/-- **Interpolation.** -/
theorem exists_phi (h0 : (0 : ℚ) ∈ X) (hg0 : g 0 = 0) :
    ∃ φ, IsPhi φ ∧ ∀ x ∈ X, ∀ k : ℤ, φ (k + x) = k + g x := by
  let φ : ℚ → ℚ := fun x => ⌊x⌋ + phi0 h0 (g := g) (Int.fract x)
  have hb : ∀ x : ℚ, 0 ≤ phi0 h0 (g := g) (Int.fract x) ∧ phi0 h0 (g := g) (Int.fract x) < 1 := by
    intro x
    have h1 := phi0_bounds hX hg hmono h0 (Int.fract_nonneg x) (Int.fract_lt_one x)
    have hl := loP_mem h0 (Int.fract_nonneg x) (X := X)
    have hg' : 0 ≤ g1 g (loP X h0 (Int.fract x) (Int.fract_nonneg x)) := by
      simp only [g1, (hX _ hl.1).2.ne, if_false]; exact (hg _ hl.1).1
    refine ⟨hg'.trans h1.1, h1.2.trans_le ?_⟩
    rcases hiP_mem (X := X) (Int.fract x) with ⟨h2 | h2, -⟩ | h2
    · simp [g1, h2]
    · simp only [g1, (hX _ h2).2.ne, if_false]; exact (hg _ h2).2.le
    · simp [g1, h2]
  refine ⟨φ, ⟨fun x y hxy => ?_, fun x => ?_, ?_⟩, fun x hx k => ?_⟩
  · simp only [φ]
    rcases lt_or_eq_of_le (Int.floor_mono hxy.le) with hf | hf
    · have := hb x
      have := hb y
      have : (⌊x⌋ : ℚ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hf
      linarith
    · have hfr : Int.fract x < Int.fract y := by
        rw [Int.fract, Int.fract, hf]; linarith
      have := phi0_mono hX hg hmono h0 (Int.fract_nonneg x) (Int.fract_lt_one y) hfr
      rw [hf]; linarith
  · simp only [φ, Int.fract_add_one, Int.floor_add_one]; push_cast; ring
  · simp only [φ, Int.floor_zero, Int.fract_zero, Int.cast_zero, zero_add]
    rw [phi0_at hX h0 h0, hg0]
  · simp only [φ]
    have hx01 := hX x hx
    have hfl : ⌊(k : ℚ) + x⌋ = k := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    have hfr : Int.fract ((k : ℚ) + x) = x := by
      rw [Int.fract, hfl]; ring
    rw [hfl, hfr, phi0_at hX h0 hx]

end Interp

end Proof
