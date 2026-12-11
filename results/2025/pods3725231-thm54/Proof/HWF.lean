import Proof.HSlot

/-!
# Hardness: the output structure is well-formed
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

variable {A : Type} [Language.turing.Structure A] [LinearOrder A]

open Classical in
noncomputable instance [Fintype A] : Fintype (OU A) := Subtype.fintype _

/-- An element of the output. -/
def mkO (t : HT) (x : Fin 5 → A) (hx : HDom t x) : OU A := ⟨(t, x), hx⟩

theorem OU.ext' {u v : OU A} (h1 : u.1.1 = v.1.1) (h2 : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h1 h2)

/-! ### The relations of the output, on two arguments -/

section Rels

variable (u v : OU A)

theorem ou_lt : Lt u v ↔ htR u.1.1 < htR v.1.1 ∨ (u.1.1 = v.1.1 ∧ toLex u.1.2 < toLex v.1.2) :=
  Iff.rfl
theorem ou_kind (k : Kind) : Kd k u ↔ kindT u.1.1 = k := Iff.rfl
theorem ou_state : R1 sState u ↔ ∃ i, u.1.1 = .idx i := Iff.rfl
theorem ou_var : R1 sVar u ↔ ∃ i, u.1.1 = .idx i := Iff.rfl
theorem ou_clock : R1 sClock u ↔ ∃ i, u.1.1 = .idx i := Iff.rfl
theorem ou_init : R1 sInit u ↔ u.1.1 = .idx .init := Iff.rfl
theorem ou_final : ¬ R1 sFinal u := id
theorem ou_src : R2 sSrc u v ↔ ∃ k, u.1.1 = .tr k ∧ SrcR k u.1.2 v.1.1 v.1.2 := Iff.rfl
theorem ou_dst : R2 sDst u v ↔ ∃ k, u.1.1 = .tr k ∧ DstR k u.1.2 v.1.1 v.1.2 := Iff.rfl
theorem ou_label : R2 sLabel u v ↔ ∃ k, u.1.1 = .tr k ∧ k ≠ .g1 ∧ k ≠ .g2 ∧
    v.1.1 = .idx (.v k) ∧ v.1.2 = u.1.2 := Iff.rfl
theorem ou_reset : R2 sReset u v ↔ ∃ k, u.1.1 = .tr k ∧ ResetR k u.1.2 v.1.1 v.1.2 := Iff.rfl
theorem ou_pRoot : R2 sPRoot u v ↔ ∃ k, u.1.1 = .tr k ∧ v.1.1 = .pn k ∧ v.1.2 = u.1.2 := Iff.rfl
theorem ou_gRoot : R2 sGRoot u v ↔ ∃ k, u.1.1 = .tr k ∧ v.1.1 = .gn k 0 ∧ v.1.2 = u.1.2 := Iff.rfl
theorem ou_left : R2 sLeft u v ↔ ∃ k, u.1.1 = .gn k 0 ∧ v.1.1 = .gn k 1 ∧ v.1.2 = u.1.2 := Iff.rfl
theorem ou_right : R2 sRight u v ↔ ∃ k, u.1.1 = .gn k 0 ∧ v.1.1 = .gn k 2 ∧ v.1.2 = u.1.2 :=
  Iff.rfl
theorem ou_aclock : R2 sAclock u v ↔ ∃ k, isTM k ∧
    ((u.1.1 = .gn k 1 ∧ v.1.1 = .idx .w) ∨ (u.1.1 = .gn k 2 ∧ v.1.1 = .idx .z)) ∧
    SlotOf k u.1.2 (v.1.2 0) (v.1.2 1) ∧ Tail2 v.1.2 := Iff.rfl
theorem ou_op (c : Cmp) : R1 (sOp c) u ↔ ∃ k, isTM k ∧ ((u.1.1 = .gn k 1 ∧ c = .eq) ∨
    (u.1.1 = .gn k 2 ∧ c = if bit1 k then .eq else .gt)) := Iff.rfl
theorem ou_neg : ¬ R1 sNeg u := id
theorem ou_idBit : ¬ R2 sIdBit u v := id
theorem ou_numBit : R2 sNumBit u v ↔ ∃ k, isTM k ∧ (u.1.1 = .gn k 1 ∨ u.1.1 = .gn k 2) ∧
    v.1.1 = .idx .init ∧ AllMin v.1.2 := Iff.rfl
theorem ou_denBit : R2 sDenBit u v ↔ ∃ k, isTM k ∧ (u.1.1 = .gn k 1 ∨ u.1.1 = .gn k 2) ∧
    v.1.1 = .idx .init ∧ AllMin v.1.2 := Iff.rfl

end Rels

/-! ### The order -/

theorem ou_irrefl (u : OU A) : ¬ Lt u u := by
  rw [ou_lt]; rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

theorem ou_trans (u v w : OU A) (h : Lt u v ∧ Lt v w) : Lt u w := by
  obtain ⟨h1, h2⟩ := h
  rw [ou_lt] at *
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · rw [← e2]; exact Or.inl h1
  · rw [e1]; exact Or.inl h2
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

theorem ou_total (u v : OU A) : Lt u v ∨ u = v ∨ Lt v u := by
  rw [ou_lt, ou_lt]
  rcases lt_trichotomy (htR u.1.1) (htR v.1.1) with h | h | h
  · exact Or.inl (Or.inl h)
  · have e := htR_inj h
    rcases lt_trichotomy (toLex u.1.2) (toLex v.1.2) with h' | h' | h'
    · exact Or.inl (Or.inr ⟨e, h'⟩)
    · exact Or.inr (Or.inl (OU.ext' e (toLex.injective h')))
    · exact Or.inr (Or.inr (Or.inr ⟨e.symm, h'⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-! ### Tuples and uniqueness -/

/-- A tuple. -/
def tup (a b c d e : A) : Fin 5 → A := ![a, b, c, d, e]

theorem eq_tup {y : Fin 5 → A} {a b c d e : A} :
    y = tup a b c d e ↔ y 0 = a ∧ y 1 = b ∧ y 2 = c ∧ y 3 = d ∧ y 4 = e := by
  constructor
  · rintro rfl; simp [tup]
  · rintro ⟨h0, h1, h2, h3, h4⟩
    funext i; fin_cases i <;> simp [tup, h0, h1, h2, h3, h4]

@[simp] theorem tup_0 (a b c d e : A) : tup a b c d e 0 = a := rfl
@[simp] theorem tup_1 (a b c d e : A) : tup a b c d e 1 = b := rfl
@[simp] theorem tup_2 (a b c d e : A) : tup a b c d e 2 = c := rfl
@[simp] theorem tup_3 (a b c d e : A) : tup a b c d e 3 = d := rfl
@[simp] theorem tup_4 (a b c d e : A) : tup a b c d e 4 = e := rfl

theorem uniq_of {R : L.Relations 2} {u : OU A} {P : HT → (Fin 5 → A) → Prop}
    (hR : ∀ v : OU A, R2 R u v ↔ P v.1.1 v.1.2) (t : HT) (y : Fin 5 → A) (hd : HDom t y)
    (hP : P t y) (hu : ∀ t' y', P t' y' → t' = t ∧ y' = y) : Uniq R u :=
  ⟨mkO t y hd, (hR _).mpr hP, fun z hz => by
    obtain ⟨a, b⟩ := hu _ _ ((hR z).mp hz)
    exact OU.ext' a b⟩

section Fin

variable [Fintype A] [Nonempty A]

theorem tail2_iff (y : Fin 5 → A) : Tail2 y ↔ y 2 = amin A ∧ y 3 = amin A ∧ y 4 = amin A := by
  simp only [Tail2, isMinA_iff]; rfl

theorem tail3_iff (y : Fin 5 → A) : Tail3 y ↔ y 3 = amin A ∧ y 4 = amin A := by
  simp only [Tail3, isMinA_iff]; rfl

theorem clockT_iff (p a : A) (y : Fin 5 → A) :
    ClockT p a y ↔ y = tup p a (amin A) (amin A) (amin A) := by
  rw [eq_tup, ClockT, tail2_iff]

theorem allMin_tup (y : Fin 5 → A) :
    AllMin y ↔ y = tup (amin A) (amin A) (amin A) (amin A) (amin A) := by
  rw [allMin_iff]
  constructor
  · rintro rfl; funext i; fin_cases i <;> rfl
  · rintro rfl; funext i; fin_cases i <;> rfl

theorem tail2_tup (p a : A) : Tail2 (tup p a (amin A) (amin A) (amin A)) := by
  rw [tail2_iff]; simp

theorem allMin_amin : AllMin (tup (amin A) (amin A) (amin A) (amin A) (amin A)) :=
  (allMin_tup _).mpr rfl

theorem tdom_mwf {k : TK} {x : Fin 5 → A} (h : TDom k x) : MWF A := h.1

theorem posn_ex (hw : MWF A) : ∃ p : A, TMPosn p := hw.2.1

end Fin

/-! ### The fields of transitions -/

section Fields

variable [Fintype A] [Nonempty A]

theorem kindT_trans {t : HT} (h : kindT t = .trans) : ∃ k, t = .tr k := by
  match t, h with
  | .tr k, _ => exact ⟨k, rfl⟩
  | .idx i, h => simp [kindT] at h
  | .pn k, h => simp [kindT] at h
  | .gn k ⟨0, _⟩, h => simp [kindT] at h
  | .gn k ⟨1, _⟩, h => simp only [kindT] at h; split_ifs at h
  | .gn k ⟨2, _⟩, h => simp only [kindT] at h; split_ifs at h

theorem src_uniq (u : OU A) (k : TK) (hu : u.1.1 = .tr k) : Uniq sSrc u := by
  have hR : ∀ v : OU A, R2 sSrc u v ↔ SrcR k u.1.2 v.1.1 v.1.2 := by
    intro v; rw [ou_src]
    constructor
    · rintro ⟨k', h1, h2⟩; rw [hu] at h1; cases h1; exact h2
    · intro h2; exact ⟨k, hu, h2⟩
  have hd : TDom k u.1.2 := by have := u.2; rw [hu] at this; exact this
  have hw := hd.1
  set x := u.1.2
  set m := amin A
  obtain ⟨lp, la, hl⟩ := exists_last (posn_ex hw)
  have lastC : ∀ t y, (t = HT.idx .ci ∧ LastSlot (y 0) (y 1) ∧ Tail2 y) →
      t = .idx .ci ∧ y = tup lp la m m m := by
    rintro t y ⟨h1, h2, h3⟩
    obtain ⟨e1, e2⟩ := last_unique h2 hl
    exact ⟨h1, eq_tup.mpr ⟨e1, e2, (tail2_iff y).mp h3⟩⟩
  have lastR : ∀ t y, (t = HT.idx .cr ∧ y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ LastSlot (y 3) (y 4)) →
      t = .idx .cr ∧ y = tup (x 0) (x 1) (x 2) lp la := by
    rintro t y ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨e1, e2⟩ := last_unique h5 hl
    exact ⟨h1, eq_tup.mpr ⟨h2, h3, h4, e1, e2⟩⟩
  have accU : ∀ t y, (t = HT.idx .acc ∧ AllMin y) → t = .idx .acc ∧ y = tup m m m m m :=
    fun t y ⟨h1, h2⟩ => ⟨h1, (allMin_tup y).mp h2⟩
  cases k
  · exact uniq_of hR (.idx .init) (tup m m m m m) allMin_amin ⟨rfl, allMin_amin⟩
      fun t y ⟨h1, h2⟩ => ⟨h1, (allMin_tup y).mp h2⟩
  · exact uniq_of hR (.idx .ci) (tup (x 0) (x 1) m m m)
      ⟨hd.2.1, tail2_tup _ _⟩ ⟨rfl, (clockT_iff _ _ _).mpr rfl⟩ fun t y ⟨h1, h2⟩ =>
      ⟨h1, (clockT_iff _ _ _).mp h2⟩
  · exact uniq_of hR (.idx .ci) (tup lp la m m m) ⟨hl.1, tail2_tup _ _⟩
      ⟨rfl, by simpa using hl, tail2_tup _ _⟩ lastC
  · exact uniq_of hR (.idx .ci) (tup lp la m m m) ⟨hl.1, tail2_tup _ _⟩
      ⟨rfl, by simpa using hl, tail2_tup _ _⟩ lastC
  · exact uniq_of hR (.idx .cr) x ⟨hd.2.1, hd.2.2.1, hd.2.2.2.1⟩ ⟨rfl, rfl⟩
      fun t y ⟨h1, h2⟩ => ⟨h1, h2⟩
  · exact uniq_of hR (.idx .cr) x ⟨hd.2.1, hd.2.2.1, hd.2.2.2.1⟩ ⟨rfl, rfl⟩
      fun t y ⟨h1, h2⟩ => ⟨h1, h2⟩
  · exact uniq_of hR (.idx .cr) (tup (x 0) (x 1) (x 2) lp la) ⟨hd.2.1, hd.2.2.1, hl.1⟩
      ⟨rfl, rfl, rfl, rfl, by simpa using hl⟩ lastR
  · exact uniq_of hR (.idx .cr) (tup (x 0) (x 1) (x 2) lp la) ⟨hd.2.1, hd.2.2.1, hl.1⟩
      ⟨rfl, rfl, rfl, rfl, by simpa using hl⟩ lastR
  · exact uniq_of hR (.idx .cr) (tup (x 0) (x 1) (x 2) lp la) ⟨hd.2.1, hd.2.2.1, hl.1⟩
      ⟨rfl, rfl, rfl, rfl, by simpa using hl⟩ lastR
  · exact uniq_of hR (.idx .cr) (tup (x 0) (x 1) (x 2) lp la) ⟨hd.2.1, hd.2.2.1, hl.1⟩
      ⟨rfl, rfl, rfl, rfl, by simpa using hl⟩ lastR
  · exact uniq_of hR (.idx .acc) (tup m m m m m) allMin_amin ⟨rfl, allMin_amin⟩ accU
  · exact uniq_of hR (.idx .acc) (tup m m m m m) allMin_amin ⟨rfl, allMin_amin⟩ accU

theorem dst_uniq (u : OU A) (k : TK) (hu : u.1.1 = .tr k) : Uniq sDst u := by
  have hR : ∀ v : OU A, R2 sDst u v ↔ DstR k u.1.2 v.1.1 v.1.2 := by
    intro v; rw [ou_dst]
    constructor
    · rintro ⟨k', h1, h2⟩; rw [hu] at h1; cases h1; exact h2
    · intro h2; exact ⟨k, hu, h2⟩
  have hd : TDom k u.1.2 := by have := u.2; rw [hu] at this; exact this
  have hw := hd.1
  set x := u.1.2
  set m := amin A
  obtain ⟨fp, fa, hf⟩ := exists_first (posn_ex hw)
  obtain ⟨h0, hh0⟩ := exists_minPos' hw
  have accU : ∀ t y, (t = HT.idx .acc ∧ AllMin y) → t = .idx .acc ∧ y = tup m m m m m :=
    fun t y ⟨h1, h2⟩ => ⟨h1, (allMin_tup y).mp h2⟩
  have accD : HDom (.idx .acc) (tup m m m m m) := allMin_amin
  cases k
  · exact uniq_of hR (.idx .ci) (tup fp fa m m m) ⟨hf.1, tail2_tup _ _⟩
      ⟨rfl, by simpa using hf, tail2_tup _ _⟩ fun t y ⟨h1, h2, h3⟩ => by
        obtain ⟨e1, e2⟩ := first_unique h2 hf
        exact ⟨h1, eq_tup.mpr ⟨e1, e2, (tail2_iff y).mp h3⟩⟩
  · obtain ⟨p', a', hn⟩ := exists_next hd.2.1 hd.2.2.1
    exact uniq_of hR (.idx .ci) (tup p' a' m m m) ⟨hn.2.1, tail2_tup _ _⟩
      ⟨rfl, by simpa using hn, tail2_tup _ _⟩ fun t y ⟨h1, h2, h3⟩ => by
        obtain ⟨e1, e2⟩ := next_unique h2 hn
        exact ⟨h1, eq_tup.mpr ⟨e1, e2, (tail2_iff y).mp h3⟩⟩
  · exact uniq_of hR (.idx .cr) (tup (x 0) (x 1) h0 fp fa) ⟨hd.2.1, hh0.1, hf.1⟩
      ⟨rfl, rfl, rfl, hh0, by simpa using hf⟩ fun t y ⟨h1, h2, h3, h4, h5⟩ => by
        obtain ⟨e1, e2⟩ := first_unique h5 hf
        exact ⟨h1, eq_tup.mpr ⟨h2, h3, minPos_unique hw h4 hh0, e1, e2⟩⟩
  · exact uniq_of hR (.idx .acc) (tup m m m m m) accD ⟨rfl, allMin_amin⟩ accU
  all_goals first
    | exact uniq_of hR (.idx .acc) (tup m m m m m) accD ⟨rfl, allMin_amin⟩ accU
    | skip
  · obtain ⟨p', a', hn⟩ := exists_next hd.2.2.2.1 hd.2.2.2.2
    exact uniq_of hR (.idx .cr) (tup (x 0) (x 1) (x 2) p' a') ⟨hd.2.1, hd.2.2.1, hn.2.1⟩
      ⟨rfl, rfl, rfl, rfl, by simpa using hn⟩ fun t y ⟨h1, h2, h3, h4, h5⟩ => by
        obtain ⟨e1, e2⟩ := next_unique h5 hn
        exact ⟨h1, eq_tup.mpr ⟨h2, h3, h4, e1, e2⟩⟩
  · obtain ⟨p', a', hn⟩ := exists_next hd.2.2.2.1 hd.2.2.2.2.1
    exact uniq_of hR (.idx .cr) (tup (x 0) (x 1) (x 2) p' a') ⟨hd.2.1, hd.2.2.1, hn.2.1⟩
      ⟨rfl, rfl, rfl, rfl, by simpa using hn⟩ fun t y ⟨h1, h2, h3, h4, h5⟩ => by
        obtain ⟨e1, e2⟩ := next_unique h5 hn
        exact ⟨h1, eq_tup.mpr ⟨h2, h3, h4, e1, e2⟩⟩
  · obtain ⟨h', hm⟩ := hd.2.2.2.2.2.2
    have hp' : TMPosn h' := by
      rcases hm with ⟨-, hs⟩ | ⟨-, hs⟩
      · exact hs.2.1
      · exact hs.1
    exact uniq_of hR (.idx .cr) (tup (x 3) (x 4) h' fp fa) ⟨hd.2.2.2.1, hp', hf.1⟩
      ⟨rfl, rfl, rfl, hm, by simpa using hf⟩ fun t y ⟨h1, h2, h3, h4, h5⟩ => by
        obtain ⟨e1, e2⟩ := first_unique h5 hf
        exact ⟨h1, eq_tup.mpr ⟨h2, h3, move_unique hw h4 hm, e1, e2⟩⟩
  · obtain ⟨h', hm⟩ := hd.2.2.2.2.2.2.1
    have hp' : TMPosn h' := by
      rcases hm with ⟨-, hs⟩ | ⟨-, hs⟩
      · exact hs.2.1
      · exact hs.1
    exact uniq_of hR (.idx .cr) (tup (x 3) (x 4) h' fp fa) ⟨hd.2.2.2.1, hp', hf.1⟩
      ⟨rfl, rfl, rfl, hm, by simpa using hf⟩ fun t y ⟨h1, h2, h3, h4, h5⟩ => by
        obtain ⟨e1, e2⟩ := first_unique h5 hf
        exact ⟨h1, eq_tup.mpr ⟨h2, h3, move_unique hw h4 hm, e1, e2⟩⟩

theorem pRoot_uniq (u : OU A) (k : TK) (hu : u.1.1 = .tr k) : Uniq sPRoot u := by
  have hd : TDom k u.1.2 := by have := u.2; rw [hu] at this; exact this
  refine uniq_of (P := fun t y => t = .pn k ∧ y = u.1.2) (fun v => ?_) (.pn k) u.1.2 hd
    ⟨rfl, rfl⟩ fun t y h => h
  rw [ou_pRoot]
  constructor
  · rintro ⟨k', h1, h2, h3⟩; rw [hu] at h1; cases h1; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨k, hu, h2, h3⟩

theorem gRoot_uniq (u : OU A) (k : TK) (hu : u.1.1 = .tr k) : Uniq sGRoot u := by
  have hd : TDom k u.1.2 := by have := u.2; rw [hu] at this; exact this
  refine uniq_of (P := fun t y => t = .gn k 0 ∧ y = u.1.2) (fun v => ?_) (.gn k 0) u.1.2 hd
    ⟨rfl, rfl⟩ fun t y h => h
  rw [ou_gRoot]
  constructor
  · rintro ⟨k', h1, h2, h3⟩; rw [hu] at h1; cases h1; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨k, hu, h2, h3⟩

end Fields

/-! ### Sorts -/

theorem kindT_gn12 (k : TK) (i : Fin 3) (hi : i ≠ 0) :
    kindT (.gn k i) = if isTM k then .cAtom else .cTop := by
  match i, hi with
  | ⟨1, _⟩, _ => rfl
  | ⟨2, _⟩, _ => rfl

theorem kindT_eq_idx {t : HT} : kindT t = .idx ↔ ∃ i, t = .idx i := by
  constructor
  · intro h
    match t, h with
    | .idx i, _ => exact ⟨i, rfl⟩
    | .tr k, h => simp [kindT] at h
    | .pn k, h => simp [kindT] at h
    | .gn k ⟨0, _⟩, h => simp [kindT] at h
    | .gn k ⟨1, _⟩, h => simp only [kindT] at h; split_ifs at h
    | .gn k ⟨2, _⟩, h => simp only [kindT] at h; split_ifs at h
  · rintro ⟨i, rfl⟩; rfl

theorem isPN_iff (u : OU A) : IsPN u ↔ ∃ k, u.1.1 = .pn k := by
  simp only [IsPN, ou_kind]
  constructor
  · intro h
    match ht : u.1.1, h with
    | .pn k, _ => exact ⟨k, rfl⟩
    | .idx i, h => simp [kindT] at h
    | .tr k, h => simp [kindT] at h
    | .gn k ⟨0, _⟩, h => simp [kindT] at h
    | .gn k ⟨1, _⟩, h => simp only [kindT] at h; split_ifs at h <;> simp at h
    | .gn k ⟨2, _⟩, h => simp only [kindT] at h; split_ifs at h <;> simp at h
  · rintro ⟨k, hk⟩; rw [hk]; left; rfl

theorem isGN_iff (u : OU A) : IsGN u ↔ ∃ k i, u.1.1 = .gn k i := by
  simp only [IsGN, ou_kind]
  constructor
  · intro h
    match ht : u.1.1, h with
    | .gn k i, _ => exact ⟨k, i, rfl⟩
    | .idx i, h => simp [kindT] at h
    | .tr k, h => simp [kindT] at h
    | .pn k, h => simp [kindT] at h
  · rintro ⟨k, i, hk⟩
    rw [hk]
    match i with
    | ⟨0, _⟩ => right; right; left; rfl
    | ⟨1, _⟩ => simp only [kindT]; split_ifs <;> simp
    | ⟨2, _⟩ => simp only [kindT]; split_ifs <;> simp

theorem htR_idx_lt (i : IK) : htR (.idx i) < 18 := by
  cases i <;> simp [htR, ikR] <;> (have := tkR_lt ‹TK›; omega)

theorem htR_nidx_ge {t : HT} (h : ∀ i, t ≠ .idx i) : 18 ≤ htR t := by
  cases t with
  | idx i => exact absurd rfl (h i)
  | tr k => simp [htR]
  | pn k => simp [htR]; omega
  | gn k i => simp [htR]; omega

/-! ### Well-formedness -/

section WFP

variable [Fintype A] [Nonempty A]

theorem srcR_idx {k : TK} {x y : Fin 5 → A} {t : HT} (h : SrcR k x t y) : ∃ i, t = .idx i := by
  cases k <;> simp only [SrcR] at h <;> exact ⟨_, h.1⟩

theorem dstR_idx {k : TK} {x y : Fin 5 → A} {t : HT} (h : DstR k x t y) : ∃ i, t = .idx i := by
  cases k <;> simp only [DstR] at h <;> exact ⟨_, h.1⟩

theorem resetR_idx {k : TK} {x y : Fin 5 → A} {t : HT} (h : ResetR k x t y) :
    ∃ i, t = .idx i := by
  cases k <;> simp only [ResetR] at h
  · rcases h.1 with h | h <;> exact ⟨_, h⟩
  · rcases h.2 with h | ⟨h, -⟩ <;> exact ⟨_, h⟩
  · rcases h.2.2 with h | ⟨h, -⟩ <;> exact ⟨_, h⟩
  · rcases h.2.2 with h | ⟨h, -⟩ <;> exact ⟨_, h⟩
  all_goals first
    | (rcases h.2.2 with h | ⟨h, -⟩ <;> exact ⟨_, h⟩)
    | exact h.elim
    | exact ⟨_, h.1⟩

theorem slotOf_exists {k : TK} {x : Fin 5 → A} (hk : isTM k) (hd : TDom k x) :
    ∃ p a, SlotOf k x p a ∧ TMPosn p := by
  by_cases hl : atLast k
  · obtain ⟨p, a, h⟩ := exists_last (posn_ex hd.1)
    exact ⟨p, a, by simp [SlotOf, hl, h], h.1⟩
  · refine ⟨x 3, x 4, by simp [SlotOf, hl], ?_⟩
    cases k <;> simp [isTM, atLast] at hk hl <;> simp only [TDom] at hd
    · exact hd.2.2.2.1
    · exact hd.2.2.2.1

theorem slotOf_unique {k : TK} {x : Fin 5 → A} {p a p' a' : A} (h1 : SlotOf k x p a)
    (h2 : SlotOf k x p' a') : p = p' ∧ a = a' := by
  simp only [SlotOf] at h1 h2
  split_ifs at h1 h2
  · exact last_unique h1 h2
  · exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

theorem kindT_cAnd {t : HT} (h : kindT t = .cAnd) : ∃ k, t = .gn k 0 := by
  match t, h with
  | .gn k ⟨0, _⟩, _ => exact ⟨k, rfl⟩
  | .idx i, h => simp [kindT] at h
  | .tr k, h => simp [kindT] at h
  | .pn k, h => simp [kindT] at h
  | .gn k ⟨1, _⟩, h => simp only [kindT] at h; split_ifs at h
  | .gn k ⟨2, _⟩, h => simp only [kindT] at h; split_ifs at h

theorem kindT_cAtom {t : HT} (h : kindT t = .cAtom) :
    ∃ k i, t = .gn k i ∧ i ≠ 0 ∧ isTM k = true := by
  match t, h with
  | .gn k ⟨0, _⟩, h => simp [kindT] at h
  | .idx i, h => simp [kindT] at h
  | .tr k, h => simp [kindT] at h
  | .pn k, h => simp [kindT] at h
  | .gn k ⟨1, _⟩, h =>
    simp only [kindT] at h; split_ifs at h with hk
    · exact ⟨k, 1, rfl, by decide, hk⟩
  | .gn k ⟨2, _⟩, h =>
    simp only [kindT] at h; split_ifs at h with hk
    · exact ⟨k, 2, rfl, by decide, hk⟩

theorem kindT_ne (t : HT) : kindT t ≠ .pInter ∧ kindT t ≠ .pCompl ∧ kindT t ≠ .pType ∧
    kindT t ≠ .pAttr ∧ kindT t ≠ .cOr := by
  match t with
  | .idx i | .tr k | .pn k | .gn k ⟨0, _⟩ => simp [kindT]
  | .gn k ⟨1, _⟩ => simp only [kindT]; split_ifs <;> simp
  | .gn k ⟨2, _⟩ => simp only [kindT]; split_ifs <;> simp

/-- The tag of the parent of a node. -/
def parT : HT → HT
  | .pn k => .tr k
  | .gn k ⟨0, _⟩ => .tr k
  | .gn k _ => .gn k 0
  | t => t

theorem par_eq {x z : OU A} (h : Par x z) : x.1.1 = parT z.1.1 ∧ x.1.2 = z.1.2 := by
  rcases h with h | h | h | h
  · obtain ⟨k, h1, h2, h3⟩ := (ou_left x z).mp h
    rw [h2, h1]; exact ⟨rfl, h3.symm⟩
  · obtain ⟨k, h1, h2, h3⟩ := (ou_right x z).mp h
    rw [h2, h1]; exact ⟨rfl, h3.symm⟩
  · obtain ⟨k, h1, h2, h3⟩ := (ou_pRoot x z).mp h
    rw [h2, h1]; exact ⟨rfl, h3.symm⟩
  · obtain ⟨k, h1, h2, h3⟩ := (ou_gRoot x z).mp h
    rw [h2, h1]; exact ⟨rfl, h3.symm⟩

theorem hdom_same {t t' : HT} {x : Fin 5 → A} {k : TK} (ht : HDom t x) (hk : ∃ i, t = .gn k i ∨ t = .tr k ∨ t = .pn k)
    (hk' : ∃ i, t' = .gn k i ∨ t' = .tr k ∨ t' = .pn k) : HDom t' x := by
  obtain ⟨i, hi⟩ := hk
  obtain ⟨i', hi'⟩ := hk'
  have : TDom k x := by rcases hi with rfl | rfl | rfl <;> exact ht
  rcases hi' with rfl | rfl | rfl <;> exact this

theorem wfp_ou : WFP (OU A) := by
  refine ⟨ou_irrefl, fun a b c h => ou_trans a b c h, ou_total, fun a => ⟨kindT a.1.1, rfl⟩,
    fun a k k' hk hk' => hk.symm.trans hk', fun a => ?_, fun a b hab => ?_, ?_,
    fun t ht => ?_, fun a b => ?_, fun a => ?_, fun a => ?_, fun a => ?_, fun x y z hx hy => ?_,
    fun x z => ?_, fun z hz => ?_⟩
  · -- index
    simp only [ou_state, ou_var, ou_clock, ou_init, ou_kind, kindT_eq_idx]
    exact ⟨id, id, id, fun h => ⟨_, h⟩, fun h => (ou_final a h).elim⟩
  · -- prefix
    simp only [ou_state, ou_var, ou_clock, ou_kind, kindT_eq_idx]
    have key : (∃ i, b.1.1 = .idx i) → ∃ i, a.1.1 = .idx i := by
      rintro ⟨i, hi⟩
      rw [ou_lt] at hab
      rcases hab with hab | ⟨e, -⟩
      · by_contra hc
        push_neg at hc
        have := htR_nidx_ge hc
        rw [hi] at hab
        have := htR_idx_lt i
        omega
      · exact ⟨i, e.trans hi⟩
    exact ⟨key, key, key, key⟩
  · -- init
    refine ⟨mkO (.idx .init) (tup (amin A) (amin A) (amin A) (amin A) (amin A)) allMin_amin, rfl,
      fun b hb => ?_⟩
    rw [ou_init] at hb
    have hd : AllMin b.1.2 := by have := b.2; rw [hb] at this; exact this
    exact OU.ext' hb ((allMin_tup _).mp hd)
  · -- fields
    obtain ⟨k, hk⟩ := kindT_trans ht
    exact ⟨src_uniq t k hk, dst_uniq t k hk, pRoot_uniq t k hk, gRoot_uniq t k hk⟩
  · -- binary
    have trK : ∀ {k : TK} {u : OU A}, u.1.1 = .tr k → Kd .trans u := fun hk => by
      rw [ou_kind, hk]; rfl
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_, fun h => (ou_idBit a b h).elim, fun h => ?_,
      fun h => ?_⟩
    · obtain ⟨k, hk, hs⟩ := (ou_src a b).mp h
      exact ⟨trK hk, (ou_state b).mpr (srcR_idx hs)⟩
    · obtain ⟨k, hk, hs⟩ := (ou_dst a b).mp h
      exact ⟨trK hk, (ou_state b).mpr (dstR_idx hs)⟩
    · obtain ⟨k, hk, -, -, hv, -⟩ := (ou_label a b).mp h
      exact ⟨trK hk, (ou_var b).mpr ⟨_, hv⟩⟩
    · obtain ⟨k, hk, hs⟩ := (ou_reset a b).mp h
      exact ⟨trK hk, (ou_clock b).mpr (resetR_idx hs)⟩
    · obtain ⟨k, hk, hp, -⟩ := (ou_pRoot a b).mp h
      exact ⟨trK hk, (isPN_iff b).mpr ⟨k, hp⟩⟩
    · obtain ⟨k, hk, hp, -⟩ := (ou_gRoot a b).mp h
      exact ⟨trK hk, (isGN_iff b).mpr ⟨k, 0, hp⟩⟩
    · obtain ⟨k, h1, h2, -⟩ := (ou_left a b).mp h
      refine ⟨(ou_lt a b).mpr (Or.inl ?_), Or.inr ⟨(isGN_iff a).mpr ⟨k, 0, h1⟩,
        (isGN_iff b).mpr ⟨k, 1, h2⟩⟩⟩
      rw [h1, h2]; simp [htR]
    · obtain ⟨k, h1, h2, -⟩ := (ou_right a b).mp h
      refine ⟨(ou_lt a b).mpr (Or.inl ?_), Or.inr ⟨(isGN_iff a).mpr ⟨k, 0, h1⟩,
        (isGN_iff b).mpr ⟨k, 2, h2⟩⟩⟩
      rw [h1, h2]; simp [htR]
    · obtain ⟨k, hk, hc, -, -⟩ := (ou_aclock a b).mp h
      rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨by rw [ou_kind, ha, kindT_gn12 k 1 (by decide), if_pos hk],
          (ou_clock b).mpr ⟨_, hb⟩⟩
      · exact ⟨by rw [ou_kind, ha, kindT_gn12 k 2 (by decide), if_pos hk],
          (ou_clock b).mpr ⟨_, hb⟩⟩
    · obtain ⟨k, hk, ha, hb, -⟩ := (ou_numBit a b).mp h
      refine ⟨Or.inr ?_, by rw [ou_kind, hb]; rfl⟩
      rcases ha with ha | ha
      · rw [ou_kind, ha, kindT_gn12 k 1 (by decide), if_pos hk]
      · rw [ou_kind, ha, kindT_gn12 k 2 (by decide), if_pos hk]
    · obtain ⟨k, hk, ha, hb, -⟩ := (ou_denBit a b).mp h
      refine ⟨Or.inr ?_, by rw [ou_kind, hb]; rfl⟩
      rcases ha with ha | ha
      · rw [ou_kind, ha, kindT_gn12 k 1 (by decide), if_pos hk]
      · rw [ou_kind, ha, kindT_gn12 k 2 (by decide), if_pos hk]
  · -- unary
    refine ⟨fun h => (ou_neg a h).elim, fun c h => Or.inr ?_⟩
    obtain ⟨k, hk, hc⟩ := (ou_op a c).mp h
    rcases hc with ⟨ha, -⟩ | ⟨ha, -⟩
    · rw [ou_kind, ha, kindT_gn12 k 1 (by decide), if_pos hk]
    · rw [ou_kind, ha, kindT_gn12 k 2 (by decide), if_pos hk]
  · -- children
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hc : Kd .cAnd a := by
        rcases h with h | h | h
        · exact absurd h (kindT_ne _).1
        · exact h
        · exact absurd h (kindT_ne _).2.2.2.2
      obtain ⟨k, hk⟩ := kindT_cAnd (show kindT a.1.1 = .cAnd from hc)
      have hd1 : HDom (.gn k 1) a.1.2 := hdom_same (k := k) (t := a.1.1) a.2 ⟨0, Or.inl hk⟩ ⟨1, Or.inl rfl⟩
      have hd2 : HDom (.gn k 2) a.1.2 := hdom_same (k := k) (t := a.1.1) a.2 ⟨0, Or.inl hk⟩ ⟨2, Or.inl rfl⟩
      refine ⟨uniq_of (P := fun t y => t = .gn k 1 ∧ y = a.1.2) (fun v => ?_) _ _ hd1 ⟨rfl, rfl⟩
        fun t y h => h, uniq_of (P := fun t y => t = .gn k 2 ∧ y = a.1.2) (fun v => ?_) _ _ hd2
        ⟨rfl, rfl⟩ fun t y h => h⟩
      · rw [ou_left]
        constructor
        · rintro ⟨k', h1, h2, h3⟩; rw [hk] at h1; cases h1; exact ⟨h2, h3⟩
        · rintro ⟨h2, h3⟩; exact ⟨k, hk, h2, h3⟩
      · rw [ou_right]
        constructor
        · rintro ⟨k', h1, h2, h3⟩; rw [hk] at h1; cases h1; exact ⟨h2, h3⟩
        · rintro ⟨h2, h3⟩; exact ⟨k, hk, h2, h3⟩
    · exact absurd h (kindT_ne _).2.1
    · intro b
      constructor
      · intro hl
        obtain ⟨k, h1, -, -⟩ := (ou_left a b).mp hl
        have hk : Kd .cAnd a := by rw [ou_kind, h1]; rfl
        rcases h with h | h | h | h | h <;> rw [ou_kind] at h hk <;> rw [hk] at h <;> cases h
      · intro hl
        obtain ⟨k, h1, -, -⟩ := (ou_right a b).mp hl
        have hk : Kd .cAnd a := by rw [ou_kind, h1]; rfl
        rcases h with h | h | h | h | h <;> rw [ou_kind] at h hk <;> rw [hk] at h <;> cases h
  · -- atoms
    have hcA : Kd .pAttr a ∨ Kd .cAtom a → ∃ k i, a.1.1 = .gn k i ∧ i ≠ 0 ∧ isTM k = true := by
      intro h
      have hc : kindT a.1.1 = .cAtom := by
        rcases h with h | h
        · exact absurd h (kindT_ne _).2.2.2.1
        · exact h
      exact kindT_cAtom hc
    have hD : ∀ k i, a.1.1 = .gn k i → TDom k a.1.2 := fun k i hai => by
      have := a.2; rw [hai] at this; exact this
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, i, hai, hi0, hk⟩ := hcA h
      have h12 : a.1.1 = .gn k 1 ∨ a.1.1 = .gn k 2 := by
        match i, hi0 with
        | ⟨1, _⟩, _ => exact Or.inl hai
        | ⟨2, _⟩, _ => exact Or.inr hai
      refine ⟨?_, fun c c' hc1 hc2 => ?_, mkO (.idx .init) (tup (amin A) (amin A) (amin A)
        (amin A) (amin A)) allMin_amin, (ou_denBit a _).mpr ⟨k, hk, h12, rfl, allMin_amin⟩⟩
      · rcases h12 with h12 | h12
        · exact ⟨.eq, (ou_op a .eq).mpr ⟨k, hk, Or.inl ⟨h12, rfl⟩⟩⟩
        · exact ⟨_, (ou_op a _).mpr ⟨k, hk, Or.inr ⟨h12, rfl⟩⟩⟩
      · obtain ⟨k1, -, c1⟩ := (ou_op a c).mp hc1
        obtain ⟨k2, -, c2⟩ := (ou_op a c').mp hc2
        rcases c1 with ⟨e1, rfl⟩ | ⟨e1, rfl⟩ <;> rcases c2 with ⟨e2, rfl⟩ | ⟨e2, rfl⟩ <;>
          rw [e1] at e2 <;> cases e2 <;> rfl
    · obtain ⟨k, i, hai, hi0, hk⟩ := hcA (Or.inr h)
      have hd := hD k i hai
      obtain ⟨p, a', hs, hp⟩ := slotOf_exists hk hd
      have key : ∀ (tg : IK), (a.1.1 = .gn k 1 ∧ tg = .w) ∨ (a.1.1 = .gn k 2 ∧ tg = .z) →
          Uniq sAclock a := by
        intro tg htg
        refine uniq_of (P := fun t y => t = .idx tg ∧ SlotOf k a.1.2 (y 0) (y 1) ∧ Tail2 y)
          (fun v => ?_) (.idx tg) (tup p a' (amin A) (amin A) (amin A))
          (by rcases htg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨hp, tail2_tup _ _⟩)
          ⟨rfl, by simpa using hs, tail2_tup _ _⟩ fun t y ⟨h1, h2, h3⟩ => ?_
        · rw [ou_aclock]
          constructor
          · rintro ⟨k', hk', hc', h2, h3⟩
            refine ⟨?_, ?_, h3⟩
            · rcases htg with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases hc' with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
                rw [e] at e' <;> cases e' <;> exact h'
            · have : k' = k := by
                rcases htg with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hc' with ⟨e', -⟩ | ⟨e', -⟩ <;>
                  rw [e] at e' <;> cases e' <;> rfl
              rw [← this]; exact h2
          · rintro ⟨h1, h2, h3⟩
            refine ⟨k, hk, ?_, h2, h3⟩
            rcases htg with ⟨e, rfl⟩ | ⟨e, rfl⟩
            · exact Or.inl ⟨e, h1⟩
            · exact Or.inr ⟨e, h1⟩
        · obtain ⟨e1, e2⟩ := slotOf_unique h2 hs
          exact ⟨h1, eq_tup.mpr ⟨e1, e2, (tail2_iff y).mp h3⟩⟩
      match i, hi0, hai with
      | ⟨1, _⟩, _, hai => exact key .w (Or.inl ⟨hai, rfl⟩)
      | ⟨2, _⟩, _, hai => exact key .z (Or.inr ⟨hai, rfl⟩)
  · -- parent
    obtain ⟨e1, e2⟩ := par_eq hx
    obtain ⟨e1', e2'⟩ := par_eq hy
    exact OU.ext' (e1.trans e1'.symm) (e2.trans e2'.symm)
  · -- side
    rintro ⟨hl, hr⟩
    obtain ⟨k, -, h2, -⟩ := (ou_left x z).mp hl
    obtain ⟨k', -, h2', -⟩ := (ou_right x z).mp hr
    rw [h2] at h2'
    cases h2'
  · -- rooted
    rcases hz with hz | hz
    · obtain ⟨k, hk⟩ := (isPN_iff z).mp hz
      have hd : HDom (.tr k) z.1.2 := hdom_same (k := k) z.2 ⟨0, Or.inr (Or.inr hk)⟩ ⟨0, Or.inr (Or.inl rfl)⟩
      exact ⟨mkO _ _ hd, Or.inr (Or.inr (Or.inl ((ou_pRoot _ z).mpr ⟨k, rfl, hk, rfl⟩)))⟩
    · obtain ⟨k, i, hk⟩ := (isGN_iff z).mp hz
      match i, hk with
      | ⟨0, _⟩, hk =>
        have hd : HDom (.tr k) z.1.2 := hdom_same (k := k) z.2 ⟨0, Or.inl hk⟩ ⟨0, Or.inr (Or.inl rfl)⟩
        exact ⟨mkO _ _ hd, Or.inr (Or.inr (Or.inr ((ou_gRoot _ z).mpr ⟨k, rfl, hk, rfl⟩)))⟩
      | ⟨1, _⟩, hk =>
        have hd : HDom (.gn k 0) z.1.2 := hdom_same (k := k) z.2 ⟨1, Or.inl hk⟩ ⟨0, Or.inl rfl⟩
        exact ⟨mkO _ _ hd, Or.inl ((ou_left _ z).mpr ⟨k, rfl, hk, rfl⟩)⟩
      | ⟨2, _⟩, hk =>
        have hd : HDom (.gn k 0) z.1.2 := hdom_same (k := k) z.2 ⟨2, Or.inl hk⟩ ⟨0, Or.inl rfl⟩
        exact ⟨mkO _ _ hd, Or.inr (Or.inl ((ou_right _ z).mpr ⟨k, rfl, hk, rfl⟩))⟩

end WFP

end Proof
