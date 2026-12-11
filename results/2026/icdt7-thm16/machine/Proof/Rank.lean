import Problem

/-! Generic facts about the rankings of 0/1 matrices. -/

namespace Thm16

open Problem

/-- The row of rationals of a 0/1 function. -/
def brow {W : ℕ} (f : Fin W → Bool) : List ℚ := List.ofFn fun c => bitToRat (f c)

/-- A row is zero. -/
def IsZ {W : ℕ} (f : Fin W → Bool) : Prop := ∀ c, f c = false

instance {W : ℕ} (f : Fin W → Bool) : Decidable (IsZ f) := by unfold IsZ; infer_instance

theorem lexLt_self : ∀ l : List ℚ, lexLt l l = false
  | [] => rfl
  | a :: l => by simp [lexLt, lexLt_self l]

theorem ahead_self (r : Param) (s : List ℚ) : ahead r s s = false := by
  cases r <;> simp [ahead, lexLt_self]

theorem lexLt_asymm : ∀ s t : List ℚ, lexLt s t = true → lexLt t s = false
  | [], _, _ => by cases ‹List ℚ› <;> rfl
  | _ :: _, [], _ => rfl
  | a :: s, b :: t, h => by
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · simp [not_lt.2 h.le, h.ne']
    · simp [lexLt_asymm s t h]

theorem ahead_asymm (r : Param) (s t : List ℚ) (h : ahead r s t = true) :
    ahead r t s = false := by
  cases r <;> simp only [ahead, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  · exact not_lt.2 h.le
  · exact not_lt.2 h.le
  · exact not_lt.2 h.le
  · exact lexLt_asymm _ _ h

theorem brow_eq_of_isZ {W : ℕ} {f g : Fin W → Bool} (hf : IsZ f) (hg : IsZ g) :
    brow f = brow g := by
  have : f = g := funext fun c => (hf c).trans (hg c).symm
  rw [this]

theorem length_brow {W : ℕ} (f : Fin W → Bool) : (brow f).length = W := by simp [brow]

theorem getElem_brow {W : ℕ} (f : Fin W → Bool) (i : ℕ) (h : i < (brow f).length) :
    (brow f)[i] = bitToRat (f ⟨i, by simpa [length_brow] using h⟩) := by
  simp [brow]

/-! ### Lexicographic order: the first one -/

theorem lexLt_first : ∀ (c : ℕ) (s t : List ℚ), s.length = t.length → c < s.length →
    (∀ i (h : i < s.length), i ≤ c → s[i] = 0) →
    (∀ i (h : i < t.length), i < c → t[i] = 0) → (∀ h : c < t.length, t[c] = 1) →
    lexLt s t = true ∧ lexLt t s = false
  | _, [], _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _, _ :: _, [], hl, _, _, _, _ => by simp at hl
  | 0, a :: s, b :: t, _, _, hs, _, htc => by
    have ha : a = 0 := hs 0 (by simp) le_rfl
    have hb : b = 1 := htc (by simp)
    subst ha hb
    simp [lexLt]
  | c + 1, a :: s, b :: t, hl, hc, hs, ht, htc => by
    have ha : a = 0 := hs 0 (by simp) (Nat.zero_le _)
    have hb : b = 0 := ht 0 (by simp) (Nat.zero_lt_succ _)
    subst ha hb
    have := lexLt_first c s t (by simpa using hl) (by simpa using hc)
      (fun i h hi => by
        have := hs (i + 1) (by simpa using h) (by omega); rwa [List.getElem_cons_succ] at this)
      (fun i h hi => by
        have := ht (i + 1) (by simpa using h) (by omega); rwa [List.getElem_cons_succ] at this)
      (fun h => by have := htc (by simpa using h); rwa [List.getElem_cons_succ] at this)
    simpa [lexLt] using this

/-- Lexicographic comparison of two 0/1 rows whose first difference is a one of `g` at `c`,
with `f` zero up to `c`. -/
theorem lexLt_brow_first {W : ℕ} (f g : Fin W → Bool) (c : Fin W)
    (hf : ∀ i : Fin W, i ≤ c → f i = false) (hg : ∀ i : Fin W, i < c → g i = false)
    (hgc : g c = true) :
    lexLt (brow f) (brow g) = true ∧ lexLt (brow g) (brow f) = false := by
  refine lexLt_first c (brow f) (brow g) (by simp [length_brow]) (by simp [length_brow])
    (fun i h hi => ?_) (fun i h hi => ?_) (fun h => ?_)
  · rw [getElem_brow, hf _ (Fin.mk_le_mk.2 hi)]; rfl
  · rw [getElem_brow, hg _ (Fin.mk_lt_mk.2 hi)]; rfl
  · rw [getElem_brow]; simp [hgc, bitToRat]

/-! ### Scores -/

theorem rowSum_brow {W : ℕ} (f : Fin W → Bool) :
    rowSum (brow f) = ((Finset.univ.filter fun c => f c = true).card : ℚ) := by
  simp only [rowSum, brow, List.sum_ofFn, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases f c <;> simp [bitToRat]

theorem rowMax_brow_of_not_isZ {W : ℕ} (f : Fin W → Bool) (h : ¬IsZ f) :
    rowMax (brow f) = ((1 : ℚ) : WithBot ℚ) := by
  obtain ⟨c, hc⟩ : ∃ c, f c = true := by
    by_contra h'; push Not at h'; exact h fun c => by simpa using h' c
  rw [rowMax, List.maximum_eq_coe_iff]
  refine ⟨List.mem_ofFn.2 ⟨c, by simp [hc, bitToRat]⟩, fun a ha => ?_⟩
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 ha
  cases f c' <;> simp [bitToRat]

theorem rowMax_brow_of_isZ {W : ℕ} (f : Fin W → Bool) (h : IsZ f) (hW : 0 < W) :
    rowMax (brow f) = ((0 : ℚ) : WithBot ℚ) := by
  rw [rowMax, List.maximum_eq_coe_iff]
  refine ⟨List.mem_ofFn.2 ⟨⟨0, hW⟩, by simp [h _, bitToRat]⟩, fun a ha => ?_⟩
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 ha
  simp [h c', bitToRat]

/-! ### Zero rows against other rows -/

theorem exists_of_not_isZ {W : ℕ} {f : Fin W → Bool} (h : ¬IsZ f) : ∃ c, f c = true := by
  by_contra h'; push Not at h'; exact h fun c => by simpa using h' c

/-- The rankings other than `r^dsc_Max`. -/
def Asc (r : Param) : Prop := r ≠ .maxDsc

theorem ahead_zz (r : Param) {W : ℕ} {f g : Fin W → Bool} (hf : IsZ f) (hg : IsZ g) :
    ahead r (brow f) (brow g) = false := by
  rw [brow_eq_of_isZ hf hg, ahead_self]

theorem ahead_zn_and (r : Param) (hr : Asc r) {W : ℕ} {f g : Fin W → Bool} (hf : IsZ f)
    (hg : ¬IsZ g) : ahead r (brow f) (brow g) = true ∧ ahead r (brow g) (brow f) = false := by
  obtain ⟨c, hc⟩ := exists_of_not_isZ hg
  have hW : 0 < W := c.pos
  cases r with
  | maxAsc =>
    simp only [ahead, rowMax_brow_of_isZ f hf hW, rowMax_brow_of_not_isZ g hg]
    norm_num
  | maxDsc => exact absurd rfl hr
  | sum =>
    simp only [ahead, rowSum_brow, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    have h0 : (Finset.univ.filter fun c => f c = true) = ∅ := by
      ext c; simp [hf c]
    have h1 : 0 < (Finset.univ.filter fun c => g c = true).card :=
      Finset.card_pos.2 ⟨c, by simp [hc]⟩
    rw [h0]
    exact ⟨by exact_mod_cast h1, by simp⟩
  | lex =>
    classical
    let P : ℕ → Prop := fun i => ∃ h : i < W, g ⟨i, h⟩ = true
    have hP : ∃ i, P i := ⟨c, c.2, hc⟩
    obtain ⟨hlt, hgc⟩ := Nat.find_spec hP
    have := lexLt_brow_first f g ⟨Nat.find hP, hlt⟩ (fun i _ => hf i) (fun i hi => by
      by_contra hne
      exact Nat.find_min hP (Fin.lt_def.1 hi) ⟨i.2, by simpa using hne⟩) hgc
    exact this

theorem ahead_zn (r : Param) (hr : Asc r) {W : ℕ} {f g : Fin W → Bool} (hf : IsZ f)
    (hg : ¬IsZ g) : ahead r (brow f) (brow g) = true := (ahead_zn_and r hr hf hg).1

theorem ahead_nz (r : Param) (hr : Asc r) {W : ℕ} {f g : Fin W → Bool} (hf : ¬IsZ f)
    (hg : IsZ g) : ahead r (brow f) (brow g) = false := (ahead_zn_and r hr hg hf).2

theorem ahead_max_nn {W : ℕ} {f g : Fin W → Bool} (hf : ¬IsZ f) (hg : ¬IsZ g) :
    ahead .maxAsc (brow f) (brow g) = false := by
  simp [ahead, rowMax_brow_of_not_isZ f hf, rowMax_brow_of_not_isZ g hg]

/-! ### Ranks with a tier of zero rows -/

section Tier

variable (r : Param) {N : ℕ} (R : Fin N → List ℚ) (Z : Fin N → Prop) [DecidablePred Z]

/-- The rows satisfying `Z` come first, all tied, before all others. -/
structure Tier : Prop where
  zz : ∀ i j, Z i → Z j → ahead r (R i) (R j) = false
  zn : ∀ i j, Z i → ¬Z j → ahead r (R i) (R j) = true
  nz : ∀ i j, ¬Z i → Z j → ahead r (R i) (R j) = false

variable {r R Z}

theorem precedes_self (i : Fin N) : precedes r R i i = false := by
  simp [precedes, ahead_self]

theorem rank_of_Z (h : Tier r R Z) {i : Fin N} (hi : Z i) :
    rank r R i = (Finset.univ.filter fun j => Z j ∧ j < i).card + 1 := by
  unfold rank
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, precedes, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  by_cases hj : Z j
  · simp [h.zz j i hj hi, h.zz i j hi hj, hj]
  · simp [h.nz j i hj hi, h.zn i j hi hj, hj]

theorem rank_of_not_Z (h : Tier r R Z) {i : Fin N} (hi : ¬Z i) :
    rank r R i = (Finset.univ.filter Z).card +
      (Finset.univ.filter fun j => ¬Z j ∧ precedes r R j i = true).card + 1 := by
  unfold rank
  congr 1
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hj : Z j
    · simp [hj, precedes, h.zn j i hj hi]
    · simp [hj]
  · rw [Finset.disjoint_filter]
    intro j _ hj hj'
    exact hj'.1 hj

theorem card_prec_lt (i : Fin N) (hi : ¬Z i) :
    (Finset.univ.filter fun j => ¬Z j ∧ precedes r R j i = true).card <
      (Finset.univ.filter fun j => ¬Z j).card := by
  apply Finset.card_lt_card
  refine ⟨fun j => by simp only [Finset.mem_filter]; tauto, fun hsub => ?_⟩
  have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  simp [precedes_self] at this

theorem card_Z_add (Z : Fin N → Prop) [DecidablePred Z] :
    (Finset.univ.filter Z).card + (Finset.univ.filter fun j => ¬Z j).card = N := by
  rw [Finset.card_filter_add_card_filter_not]; simp

/-- Bounds on the rank of a row outside the tier. -/
theorem rank_bounds_of_not_Z (h : Tier r R Z) {i : Fin N} (hi : ¬Z i) :
    (Finset.univ.filter Z).card + 1 ≤ rank r R i ∧ rank r R i ≤ N := by
  rw [rank_of_not_Z h hi]
  have := card_prec_lt (R := R) (r := r) i hi
  have := card_Z_add Z
  omega

end Tier

/-- Every rank is between `1` and `N`. -/
theorem rank_le (r : Param) {N : ℕ} (R : Fin N → List ℚ) (i : Fin N) : rank r R i ≤ N := by
  unfold rank
  have : (Finset.univ.filter fun j => precedes r R j i = true).card < N := by
    calc _ < (Finset.univ : Finset (Fin N)).card := by
          apply Finset.card_lt_card
          refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
          have := hsub (Finset.mem_univ i)
          simp [precedes_self] at this
      _ = N := by simp
  omega

/-- The maximum displacement is at most the number of rows. -/
theorem maxDisplacement_le {N : ℕ} (π₀ π : Fin N → ℕ) (h₀ : ∀ i, 1 ≤ π₀ i ∧ π₀ i ≤ N)
    (h : ∀ i, 1 ≤ π i ∧ π i ≤ N) : maxDisplacement π₀ π ≤ N := by
  unfold maxDisplacement
  refine Finset.sup_le fun i _ => ?_
  have := h₀ i; have := h i
  omega

/-- Computing the maximum displacement from a bound and a witness. -/
theorem maxDisplacement_eq {N : ℕ} (π₀ π : Fin N → ℕ) (V : ℕ)
    (hle : ∀ i, Int.natAbs ((π i : ℤ) - (π₀ i : ℤ)) ≤ V)
    (hex : ∃ i, Int.natAbs ((π i : ℤ) - (π₀ i : ℤ)) = V) : maxDisplacement π₀ π = V := by
  unfold maxDisplacement
  apply le_antisymm (Finset.sup_le fun i _ => hle i)
  obtain ⟨i, hi⟩ := hex
  rw [← hi]
  exact Finset.le_sup (f := fun i => Int.natAbs ((π i : ℤ) - (π₀ i : ℤ))) (Finset.mem_univ i)

end Thm16
