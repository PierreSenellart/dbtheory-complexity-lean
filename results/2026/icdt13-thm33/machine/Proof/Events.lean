import Proof.Machine

/-!
# Positions of events in an output list
-/

namespace Proof

variable {β : Type} (O : List (Option β))

/-- The number of events before position `x`. -/
def cnt (x : ℕ) : ℕ := ((O.take x).filterMap id).length

/-- `x` is the position of the event of index `j`. -/
def IsEvAt (x j : ℕ) : Prop := ∃ hx : x < O.length, (O[x]).isSome ∧ cnt O x = j

/-- There is an event at `x`. -/
def IsEv (x : ℕ) : Prop := ∃ hx : x < O.length, (O[x]).isSome

variable {O}

theorem cnt_zero : cnt O 0 = 0 := by simp [cnt]

theorem cnt_succ {x : ℕ} (hx : x < O.length) :
    cnt O (x + 1) = cnt O x + (if (O[x]).isSome then 1 else 0) := by
  unfold cnt
  rw [← List.take_append_getElem hx, List.filterMap_append]
  cases h : O[x] <;> simp [h]

theorem cnt_of_le {x : ℕ} (hx : O.length ≤ x) : cnt O x = (O.filterMap id).length := by
  unfold cnt; rw [List.take_of_length_le hx]

theorem cnt_mono {x y : ℕ} (h : x ≤ y) : cnt O x ≤ cnt O y := by
  unfold cnt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.filterMap_append, List.length_append]
  omega

theorem cnt_le (x : ℕ) : cnt O x ≤ (O.filterMap id).length := by
  rcases le_or_gt O.length x with h | h
  · rw [cnt_of_le h]
  · rw [← cnt_of_le (le_refl O.length)]; exact cnt_mono h.le

theorem getElem_filterMap_cnt {x : ℕ} (hx : x < O.length) {e : β} (he : O[x] = some e) :
    (O.filterMap id)[cnt O x]? = some e := by
  unfold cnt
  have hO : O = O.take x ++ (O[x] :: O.drop (x + 1)) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  nth_rewrite 1 [hO]
  rw [List.filterMap_append, List.filterMap_cons, he]
  simp

theorem cnt_lt_of_lt {x y : ℕ} (hx : x < O.length) (hev : (O[x]).isSome) (h : x < y) :
    cnt O x < cnt O y := by
  have := cnt_succ hx
  rw [hev] at this
  simp only [↓reduceIte] at this
  have := cnt_mono (O := O) (show x + 1 ≤ y by omega)
  omega

theorem IsEvAt.unique {x y j : ℕ} (hx : IsEvAt O x j) (hy : IsEvAt O y j) : x = y := by
  obtain ⟨hx, hex, rfl⟩ := hx
  obtain ⟨hy, hey, hc⟩ := hy
  rcases lt_trichotomy x y with h | h | h
  · have := cnt_lt_of_lt hx hex h; omega
  · exact h
  · have := cnt_lt_of_lt hy hey h; omega

theorem IsEvAt.lt_iff {x y j j' : ℕ} (hx : IsEvAt O x j) (hy : IsEvAt O y j') : x < y ↔ j < j' := by
  obtain ⟨hx, hex, rfl⟩ := hx
  obtain ⟨hy, hey, rfl⟩ := hy
  constructor
  · exact cnt_lt_of_lt hx hex
  · intro h
    by_contra h'
    rcases lt_or_eq_of_le (not_lt.mp h') with h'' | h''
    · have := cnt_lt_of_lt hy hey h''; omega
    · subst h''; omega

theorem exists_isEvAt {j : ℕ} (hj : j < (O.filterMap id).length) : ∃ x, IsEvAt O x j := by
  -- discrete intermediate value: the first `x` with `j < cnt O (x + 1)`
  have hex : ∃ x, j < cnt O (x + 1) := ⟨O.length, by
    rw [cnt_of_le (by omega)]; exact hj⟩
  classical
  let x := Nat.find hex
  have hx : j < cnt O (x + 1) := Nat.find_spec hex
  have hmin : ¬ j < cnt O x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, cnt_zero]; omega
    · have := Nat.find_min hex (show x - 1 < x by omega)
      rwa [show x - 1 + 1 = x by omega] at this
  have hxl : x < O.length := by
    by_contra h
    rw [cnt_of_le (by omega), ← cnt_of_le (O := O) (x := x) (by omega)] at hx
    exact hmin hx
  have hs := cnt_succ hxl
  refine ⟨x, hxl, ?_, ?_⟩
  · by_contra h
    rw [Bool.not_eq_true] at h
    rw [h] at hs
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs
    omega
  · cases h : (O[x]).isSome
    · rw [h] at hs; simp at hs; omega
    · rw [h] at hs; simp at hs; omega

theorem isEvAt_cnt {x : ℕ} (hx : x < O.length) (hev : (O[x]).isSome) : IsEvAt O x (cnt O x) :=
  ⟨hx, hev, rfl⟩

theorem IsEvAt.lt_length {x j : ℕ} (h : IsEvAt O x j) : j < (O.filterMap id).length := by
  obtain ⟨hx, hev, rfl⟩ := h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hev
  have := getElem_filterMap_cnt hx he
  exact (List.getElem?_eq_some_iff.mp this).1

theorem IsEvAt.getElem {x j : ℕ} (h : IsEvAt O x j) :
    O[x]'h.1 = some ((O.filterMap id)[j]'h.lt_length) := by
  have hl := h.lt_length
  obtain ⟨hx, hev, hc⟩ := h
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hev
  have h2 := getElem_filterMap_cnt hx he
  rw [hc, List.getElem?_eq_getElem hl] at h2
  exact he.trans (Option.some_inj.mpr (Option.some_inj.mp h2).symm)

theorem IsEv.isEvAt {x : ℕ} (h : IsEv O x) : IsEvAt O x (cnt O x) := ⟨h.1, h.2, rfl⟩

theorem IsEvAt.isEv {x j : ℕ} (h : IsEvAt O x j) : IsEv O x := ⟨h.1, h.2.1⟩

/-- Consecutive events. -/
theorem next_iff {x y j : ℕ} (hx : IsEvAt O x j) (hy : IsEv O y) :
    (x < y ∧ ∀ z, x < z → z < y → ¬ IsEv O z) ↔ IsEvAt O y (j + 1) := by
  constructor
  · rintro ⟨hxy, hbetween⟩
    have hy' := hy.isEvAt
    have hlt := (hx.lt_iff hy').mp hxy
    by_contra hne
    have : j + 1 < cnt O y := by
      rcases lt_or_eq_of_le (show j + 1 ≤ cnt O y by omega) with h | h
      · exact h
      · exact absurd (h ▸ hy') hne
    obtain ⟨z, hz⟩ := exists_isEvAt (show j + 1 < (O.filterMap id).length by
      have := hy'.lt_length; omega)
    exact hbetween z ((hx.lt_iff hz).mpr (by omega)) ((hz.lt_iff hy').mpr this) hz.isEv
  · intro hy'
    refine ⟨(hx.lt_iff hy').mpr (by omega), fun z hxz hzy hz => ?_⟩
    have hz' := hz.isEvAt
    have h1 := (hx.lt_iff hz').mp hxz
    have h2 := (hz'.lt_iff hy').mp hzy
    omega

end Proof
