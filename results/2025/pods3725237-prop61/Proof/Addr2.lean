import Proof.Addr

/-! # The positions of the corridor as numbers -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B]

open Classical in
/-- The digits, in scan order. -/
noncomputable def digs (es : List B) : List B := es.filter fun x => decide (WTDig x)

open Classical in
/-- The value of an address. -/
noncomputable def vS (es : List B) (s : B → Prop) : ℕ := valL (fun y => decide (s y)) (digs es)

theorem posn_iff (p : WPoint B) : (wideTileData B).Posn p ↔ ∃ s, p = Sum.inl s ∧ ∀ x, s x → WTDig x := by
  rcases p with s | x
  · simp [wideTileData, wtpPosn]
  · simp [wideTileData, wtpPosn]

theorem le_inl (s t : B → Prop) : (wideTileData B).Le (Sum.inl s) (Sum.inl t) ↔ WMSetLe WTLe s t := by
  simp [wideTileData, wtpLe]

variable {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
include hs hlin

theorem digs_scan : IsScanP WTDig (digs es) := by
  classical
  refine ⟨hs.nodup.filter _, fun x => ?_, hs.sorted.filter _⟩
  simp [digs, hs.mem x]

theorem vS_lt (s : B → Prop) : vS es s < 2 ^ (digs es).length := valL_lt _ _

theorem vS_eq_iff {s t : B → Prop} (hs' : ∀ x, s x → WTDig x) (ht' : ∀ x, t x → WTDig x) :
    vS es s = vS es t ↔ ∀ x, s x ↔ t x := by
  classical
  constructor
  · intro h x
    by_cases hx : WTDig x
    · have := valL_inj _ h x (((digs_scan hs hlin).mem x).mpr hx)
      simpa using this
    · exact iff_of_false (fun h => hx (hs' x h)) (fun h => hx (ht' x h))
  · intro h
    unfold vS
    exact valL_congr _ fun d _ => by simp [h d]

theorem vS_lt_iff {s t : B → Prop} (hs' : ∀ x, s x → WTDig x) (ht' : ∀ x, t x → WTDig x) :
    vS es s < vS es t ↔ ∃ x, (∀ y, (WTLe y x ∧ ¬ WTLe x y) → (s y ↔ t y)) ∧ ¬ s x ∧ t x := by
  classical
  unfold vS
  rw [valL_lt_iff (digs_scan hs hlin) hlin]
  constructor
  · rintro ⟨x, -, h1, h2, h3⟩
    refine ⟨x, fun y ⟨hy1, hy2⟩ => ?_, by simpa using h1, by simpa using h2⟩
    by_cases hd : WTDig y
    · have := h3 y (((digs_scan hs hlin).mem y).mpr hd) hy1 (fun h => hy2 (h ▸ hlin.1 _))
      simpa using this
    · exact iff_of_false (fun h => hd (hs' y h)) (fun h => hd (ht' y h))
  · rintro ⟨x, h1, h2, h3⟩
    refine ⟨x, ((digs_scan hs hlin).mem x).mpr (ht' x h3), by simpa using h2, by simpa using h3,
      fun y _ hy1 hy2 => ?_⟩
    have := h1 y ⟨hy1, fun h => hy2 (hlin.2.2.1 _ _ hy1 h)⟩
    simp [this]

theorem wmSetLe_iff {s t : B → Prop} (hs' : ∀ x, s x → WTDig x) (ht' : ∀ x, t x → WTDig x) :
    WMSetLe WTLe s t ↔ vS es s ≤ vS es t := by
  rw [WMSetLe, le_iff_eq_or_lt, vS_eq_iff hs hlin hs' ht', vS_lt_iff hs hlin hs' ht']

theorem exists_vS [Finite B] (m : ℕ) (hm : m < 2 ^ (digs es).length) :
    ∃ s : B → Prop, (∀ x, s x → WTDig x) ∧ vS es s = m := by
  classical
  obtain ⟨b, hb⟩ := valL_surj (digs es) (digs_scan hs hlin).nodup m hm
  refine ⟨fun y => b y = true ∧ WTDig y, fun x h => h.2, ?_⟩
  rw [← hb]
  unfold vS
  exact valL_congr _ fun d hd => by
    have := ((digs_scan hs hlin).mem d).mp hd
    simp [this]

/-! ### Positions of the wide tile system -/

theorem minPos_iff (s : B → Prop) :
    MinPos (wideTileData B).Le (wideTileData B).Posn (Sum.inl s) ↔
      (∀ x, s x → WTDig x) ∧ vS es s = 0 := by
  constructor
  · rintro ⟨hp, hmin⟩
    rw [posn_iff] at hp
    obtain ⟨s', hs'', hd⟩ := hp
    cases hs''
    refine ⟨hd, ?_⟩
    have := hmin (Sum.inl fun _ => False) ((posn_iff _).mpr ⟨_, rfl, fun _ h => h.elim⟩)
    rw [le_inl, wmSetLe_iff hs hlin hd (fun _ h => h.elim)] at this
    have h0 : vS es (fun _ : B => False) = 0 := by
      classical
      unfold vS
      exact (valL_zero_iff _ _).mpr fun d _ => by simp
    omega
  · rintro ⟨hd, h0⟩
    refine ⟨(posn_iff _).mpr ⟨s, rfl, hd⟩, fun q hq => ?_⟩
    obtain ⟨t, rfl, ht⟩ := (posn_iff q).mp hq
    rw [le_inl, wmSetLe_iff hs hlin hd ht, h0]
    exact Nat.zero_le _

theorem maxPos_iff [Finite B] (s : B → Prop) :
    MaxPos (wideTileData B).Le (wideTileData B).Posn (Sum.inl s) ↔
      (∀ x, s x → WTDig x) ∧ vS es s = 2 ^ (digs es).length - 1 := by
  have hpos : 0 < 2 ^ (digs es).length := Nat.two_pow_pos _
  constructor
  · rintro ⟨hp, hmax⟩
    rw [posn_iff] at hp
    obtain ⟨s', hs'', hd⟩ := hp
    cases hs''
    refine ⟨hd, ?_⟩
    obtain ⟨t, ht, htv⟩ := exists_vS hs hlin (2 ^ (digs es).length - 1) (by omega)
    have := hmax (Sum.inl t) ((posn_iff _).mpr ⟨_, rfl, ht⟩)
    rw [le_inl, wmSetLe_iff hs hlin ht hd, htv] at this
    have := vS_lt hs hlin (es := es) s
    omega
  · rintro ⟨hd, h0⟩
    refine ⟨(posn_iff _).mpr ⟨s, rfl, hd⟩, fun q hq => ?_⟩
    obtain ⟨t, rfl, ht⟩ := (posn_iff q).mp hq
    rw [le_inl, wmSetLe_iff hs hlin ht hd, h0]
    have := vS_lt hs hlin (es := es) t
    omega

theorem succPos_iff [Finite B] (s t : B → Prop) :
    SuccPos (wideTileData B).Le (wideTileData B).Posn (Sum.inl s) (Sum.inl t) ↔
      (∀ x, s x → WTDig x) ∧ (∀ x, t x → WTDig x) ∧ vS es t = vS es s + 1 := by
  constructor
  · rintro ⟨hp, hq, hle, hne, hbetween⟩
    obtain ⟨s', hs'', hd⟩ := (posn_iff _).mp hp
    cases hs''
    obtain ⟨t', ht'', ht⟩ := (posn_iff _).mp hq
    cases ht''
    refine ⟨hd, ht, ?_⟩
    rw [le_inl, wmSetLe_iff hs hlin hd ht] at hle
    have hne' : vS es s ≠ vS es t := by
      intro h
      apply hne
      congr 1
      funext x
      exact propext ((vS_eq_iff hs hlin hd ht).mp h x)
    by_contra hc
    obtain ⟨r, hr, hrv⟩ := exists_vS hs hlin (vS es s + 1) (by
      have := vS_lt hs hlin (es := es) t; omega)
    rcases hbetween (Sum.inl r) ((posn_iff _).mpr ⟨_, rfl, hr⟩)
      (by rw [le_inl, wmSetLe_iff hs hlin hd hr]; omega)
      (by rw [le_inl, wmSetLe_iff hs hlin hr ht]; omega) with h | h
    · have := congrArg (vS es) (Sum.inl.inj h); omega
    · have := congrArg (vS es) (Sum.inl.inj h); omega
  · rintro ⟨hd, ht, hv⟩
    refine ⟨(posn_iff _).mpr ⟨s, rfl, hd⟩, (posn_iff _).mpr ⟨t, rfl, ht⟩,
      by rw [le_inl, wmSetLe_iff hs hlin hd ht]; omega, fun h => ?_, fun q hq h1 h2 => ?_⟩
    · have := congrArg (vS es) (Sum.inl.inj h); omega
    · obtain ⟨r, rfl, hr⟩ := (posn_iff q).mp hq
      rw [le_inl, wmSetLe_iff hs hlin hd hr] at h1
      rw [le_inl, wmSetLe_iff hs hlin hr ht] at h2
      rcases Nat.lt_or_ge (vS es s) (vS es r) with h | h
      · have hrt : vS es r = vS es t := by omega
        right
        congr 1
        funext x
        exact propext ((vS_eq_iff hs hlin hr ht).mp hrt x)
      · have hrs : vS es r = vS es s := by omega
        left
        congr 1
        funext x
        exact propext ((vS_eq_iff hs hlin hr hd).mp hrs x)

end Proof
