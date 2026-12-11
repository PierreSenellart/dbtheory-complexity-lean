import Proof.GadgetK

/-! # The language of `K` in index form -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B]

/-- The default block. -/
def dblk : Blk B := (false, fun _ => (false, false))

/-- Row start of the `k`-th block. -/
abbrev hdK (l : List (Blk B)) (k : ℕ) : Bool := (l.getD k dblk).1
/-- Cells of the `k`-th block. -/
abbrev cdK (l : List (Blk B)) (k : ℕ) : B → Bool × Bool := (l.getD k dblk).2

/-- All digits are one. -/
def AllOnes (c : B → Bool × Bool) : Prop := ∀ y, WTDig y → (c y).1 = true

/-- The single mark of the cells. -/
def OneMarkK (c : B → Bool × Bool) (t : B) : Prop := (c t).2 = true ∧ ∀ z, (c z).2 = true → z = t

/-- The facts on a block alone. -/
def CellFacts (h : Bool) (c : B → Bool × Bool) (t : B) : Prop :=
  (∀ y, (c y).1 = true → WTDig y) ∧ OneMarkK c t ∧ WTTile t ∧
    (h = true → (∀ y, (c y).1 = false) ∧ WTEdgeL t)

/-- The facts on the transition between two blocks. -/
def Bound (pOn : Prop) (pT : B) (h : Bool) (t : B) : Prop :=
  (h = true → pOn ∧ WTEdgeR pT) ∧ (h = false → ¬ pOn ∧ WTHoriz pT t)

/-- The rest of a word of `K` after a block, in index form. -/
def KRI (a on : Bool) (sl : B) (l : List (Blk B)) : Prop :=
  ∃ T : ℕ → B,
    (∀ k < l.length, CellFacts (hdK l k) (cdK l k) (T k)) ∧
    (∀ k < l.length, Bound (if k = 0 then on = true else AllOnes (cdK l (k - 1)))
      (if k = 0 then sl else T (k - 1)) (hdK l k) (T k)) ∧
    (if l.length = 0 then on = true ∧ WTEdgeR sl
      else AllOnes (cdK l (l.length - 1)) ∧ WTEdgeR (T (l.length - 1))) ∧
    ((a = true ∧ ∀ j < l.length, hdK l j = false) ∨
      ∃ k < l.length, WTAcc (T k) ∧ ∀ j, k < j → j < l.length → hdK l j = false)

theorem phiK_iff (r0 f : Bool) (c : B → Bool × Bool) {es : List B} (hes : ∀ x, x ∈ es) (a : Bool)
    (sl : B) (on' a' : Bool) (sl' : B) :
    PhiK r0 f c es false true a sl true on' a' sl' ↔
      CellFacts f c sl' ∧ (f = false → WTHoriz sl sl') ∧ (r0 = true → f = true → WTStart sl') ∧
        (on' = true ↔ AllOnes c) ∧ (a' = true ↔ a = true ∨ WTAcc sl') := by
  unfold PhiK CellFacts OneMarkK AllOnes
  simp only [hes, true_implies, true_and, Bool.false_eq_true, false_and, and_false, false_or,
    forall_const]
  constructor
  · rintro ⟨h1, h2, h3, ⟨-, h, -⟩ | ⟨t, h4, h5, h6, h7, h8, rfl, h9⟩⟩
    · cases h
    · refine ⟨⟨h1, ⟨h4, h5⟩, h6, fun hf => ⟨h2 hf, by simpa [hf] using h7⟩⟩,
        fun hf => by simpa [hf] using h7, h8, h3, h9⟩
  · rintro ⟨⟨h1, ⟨h4, h5⟩, h6, h7⟩, h8, h9, h3, h10⟩
    refine ⟨h1, fun hf => (h7 hf).1, h3, Or.inr ⟨sl', h4, h5, h6, ?_, h9, rfl, h10⟩⟩
    cases f
    · simpa using h8 rfl
    · simpa using (h7 rfl).2

@[simp] theorem hdK_cons_zero (b : Blk B) (l : List (Blk B)) : hdK (b :: l) 0 = b.1 := rfl
@[simp] theorem hdK_cons_succ (b : Blk B) (l : List (Blk B)) (k : ℕ) :
    hdK (b :: l) (k + 1) = hdK l k := rfl
@[simp] theorem cdK_cons_zero (b : Blk B) (l : List (Blk B)) : cdK (b :: l) 0 = b.2 := rfl
@[simp] theorem cdK_cons_succ (b : Blk B) (l : List (Blk B)) (k : ℕ) :
    cdK (b :: l) (k + 1) = cdK l k := rfl

open Classical in
theorem kri_cons (a on : Bool) (sl : B) (h : Bool) (c : B → Bool × Bool) (l : List (Blk B)) :
    KRI a on sl ((h, c) :: l) ↔ ∃ t, CellFacts h c t ∧ Bound (on = true) sl h t ∧
      KRI ((if h = true then false else a) || decide (WTAcc t)) (decide (AllOnes c)) t l := by
  constructor
  · rintro ⟨T, h1, h2, h3, h4⟩
    refine ⟨T 0, h1 0 (by simp), by simpa using h2 0 (by simp), fun k => T (k + 1), ?_, ?_, ?_, ?_⟩
    · intro k hk
      simpa using h1 (k + 1) (by simp; omega)
    · intro k hk
      have := h2 (k + 1) (by simp; omega)
      cases k with
      | zero => simpa using this
      | succ k => simpa using this
    · have := h3
      simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at this
      split_ifs with hl
      · rw [hl] at this; simpa using this
      · obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, by omega⟩
        rw [hk] at this ⊢
        simpa using this
    · rcases h4 with ⟨ha, hj⟩ | ⟨k, hk, hacc, hj⟩
      · left
        have hh : h = false := by simpa using hj 0 (by simp)
        refine ⟨by simp [hh, ha], fun j hj' => by simpa using hj (j + 1) (by simp; omega)⟩
      · cases k with
        | zero =>
          left
          exact ⟨by simp [hacc], fun j hj' => by simpa using hj (j + 1) (by omega) (by simp; omega)⟩
        | succ k =>
          right
          exact ⟨k, by simp at hk; omega, hacc, fun j hj1 hj2 => by
            simpa using hj (j + 1) (by omega) (by simp; omega)⟩
  · rintro ⟨t, hc, hb, T, h1, h2, h3, h4⟩
    refine ⟨fun k => if k = 0 then t else T (k - 1), ?_, ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using hc
      | succ k => simpa using h1 k (by simp at hk; omega)
    · intro k hk
      cases k with
      | zero => simpa using hb
      | succ k =>
        have := h2 k (by simp at hk; omega)
        cases k with
        | zero => simpa using this
        | succ k => simpa using this
    · simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      split_ifs at h3 with hl
      · rw [hl]; simpa using h3
      · obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, by omega⟩
        rw [hk] at h3 ⊢
        simpa using h3
    · rcases h4 with ⟨ha, hj⟩ | ⟨k, hk, hacc, hj⟩
      · by_cases hacc : WTAcc t
        · right
          refine ⟨0, by simp, by simpa using hacc, fun j hj1 hj2 => ?_⟩
          obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          simpa using hj j (by simp at hj2; omega)
        · left
          have : (if h = true then false else a) = true := by simpa [hacc] using ha
          refine ⟨by cases h <;> simp_all, fun j hj' => ?_⟩
          cases j with
          | zero => cases h <;> simp_all
          | succ j => simpa using hj j (by simp at hj'; omega)
      · right
        refine ⟨k + 1, by simp; omega, by simpa using hacc, fun j hj1 hj2 => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simpa using hj j (by omega) (by simp at hj2; omega)

open Classical in
theorem krest_iff {es : List B} (hes : ∀ x, x ∈ es) :
    ∀ (l : List (Blk B)) (r0 a on : Bool) (sl : B), KRest es r0 a on sl l ↔ KRI a on sl l
  | [], r0, a, on, sl => by
    simp only [KRest, KRI, List.length_nil, ↓reduceIte]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun _ => sl, fun k hk => absurd hk (Nat.not_lt_zero _),
        fun k hk => absurd hk (Nat.not_lt_zero _), ⟨h1, h3⟩,
        Or.inl ⟨h2, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
    · rintro ⟨T, -, -, ⟨h1, h3⟩, ⟨h2, -⟩ | ⟨k, hk, -⟩⟩
      · exact ⟨h1, h2, h3⟩
      · exact absurd hk (Nat.not_lt_zero _)
  | (h, c) :: l, r0, a, on, sl => by
    rw [kri_cons, KRest]
    constructor
    · rintro ⟨hb, on', a', sl', hphi, hrest⟩
      rw [phiK_iff _ _ _ hes] at hphi
      obtain ⟨hc, hh, -, hon, ha⟩ := hphi
      rw [krest_iff hes l] at hrest
      refine ⟨sl', hc, ?_, ?_⟩
      · cases h
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb
          exact ⟨fun h' => absurd h' (by decide), fun _ => ⟨(fun h' => by rw [hb] at h'; cases h'),
            hh rfl⟩⟩
        · simp only [↓reduceIte] at hb
          exact ⟨fun _ => hb, fun h' => absurd h' (by decide)⟩
      · have e1 : on' = decide (AllOnes c) := by
          rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hon
        have e2 : a' = ((if h = true then false else a) || decide (WTAcc sl')) := by
          rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff]; exact ha
        rw [← e1, ← e2]; exact hrest
    · rintro ⟨t, hc, ⟨hb1, hb2⟩, hrest⟩
      refine ⟨?_, decide (AllOnes c), (if h = true then false else a) || decide (WTAcc t), t, ?_,
        (krest_iff hes l _ _ _ _).mpr hrest⟩
      · cases h
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := (hb2 rfl).1
          cases on <;> simp_all
        · simpa using hb1 rfl
      · rw [phiK_iff _ _ _ hes]
        refine ⟨hc, fun hf => (hb2 hf).2, fun h1 h2 => by simp [h2] at h1, by simp, by simp⟩

/-- A word of `K`, in index form. -/
def KVflat (l : List (Blk B)) : Prop :=
  ∃ T : ℕ → B, 0 < l.length ∧ hdK l 0 = true ∧ WTStart (T 0) ∧
    (∀ k < l.length, CellFacts (hdK l k) (cdK l k) (T k)) ∧
    (∀ k, 0 < k → k < l.length → Bound (AllOnes (cdK l (k - 1))) (T (k - 1)) (hdK l k) (T k)) ∧
    AllOnes (cdK l (l.length - 1)) ∧ WTEdgeR (T (l.length - 1)) ∧
    ∃ k < l.length, WTAcc (T k) ∧ ∀ j, k < j → j < l.length → hdK l j = false

open Classical in
theorem kvflat_cons (c : B → Bool × Bool) (l : List (Blk B)) :
    KVflat ((true, c) :: l) ↔ ∃ t, CellFacts true c t ∧ WTStart t ∧
      KRI (decide (WTAcc t)) (decide (AllOnes c)) t l := by
  constructor
  · rintro ⟨T, -, -, hst, h1, h2, h3, h4, k, hk, hacc, hj⟩
    refine ⟨T 0, by simpa using h1 0 (by simp), hst, fun k => T (k + 1), ?_, ?_, ?_, ?_⟩
    · intro k hk
      simpa using h1 (k + 1) (by simp; omega)
    · intro k hk
      have := h2 (k + 1) (by omega) (by simp; omega)
      cases k with
      | zero => simpa using this
      | succ k => simpa using this
    · split_ifs with hl
      · simp only [List.length_cons, hl, zero_add, Nat.sub_self, cdK_cons_zero] at h3 h4
        exact ⟨by simpa using h3, h4⟩
      · obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
        simp only [List.length_cons, hm, Nat.add_sub_cancel, cdK_cons_succ] at h3 h4 ⊢
        exact ⟨h3, h4⟩
    · cases k with
      | zero =>
        left
        exact ⟨by simpa using hacc, fun j hj' => by simpa using hj (j + 1) (by omega) (by simp; omega)⟩
      | succ k =>
        right
        exact ⟨k, by simp at hk; omega, hacc, fun j hj1 hj2 => by
          simpa using hj (j + 1) (by omega) (by simp; omega)⟩
  · rintro ⟨t, hc, hst, T, h1, h2, h3, h4⟩
    refine ⟨fun k => if k = 0 then t else T (k - 1), by simp, rfl, by simpa using hst, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using hc
      | succ k => simpa using h1 k (by simp at hk; omega)
    · intro k hk0 hk
      obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have := h2 k (by simp at hk; omega)
      cases k with
      | zero => simpa using this
      | succ k => simpa using this
    · split_ifs at h3 with hl
      · simp only [List.length_cons, hl, zero_add, Nat.sub_self, cdK_cons_zero]
        simpa using h3.1
      · obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
        simp only [List.length_cons, hm, Nat.add_sub_cancel, cdK_cons_succ] at h3 ⊢
        exact h3.1
    · split_ifs at h3 with hl
      · simp only [List.length_cons, hl, zero_add, Nat.sub_self, ↓reduceIte]
        exact h3.2
      · obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
        simp only [List.length_cons, hm, Nat.add_sub_cancel] at h3 ⊢
        simpa using h3.2
    · rcases h4 with ⟨ha, hj⟩ | ⟨k, hk, hacc, hj⟩
      · refine ⟨0, by simp, by simpa using ha, fun j hj1 hj2 => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simpa using hj j (by simp at hj2; omega)
      · refine ⟨k + 1, by simp; omega, by simpa using hacc, fun j hj1 hj2 => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simpa using hj j (by omega) (by simp at hj2; omega)

/-- **The language of `K`, in index form.** -/
theorem k_accepts_flat [LinearOrder B] [Finite B] [Nonempty B] {es : List B} (hs : IsScan es)
    (hlin : IsLinOrd (WTLe (A := B))) {y0 : B} {rest : List B} (hes : es = y0 :: rest) (yo : B)
    (w : List (Fin 8)) :
    w ∈ (semNFA .K yo).accepts ↔ w = [LDol, LBang] ∨
      ∃ blks, w = LDol :: (blksWord es blks ++ [LBang]) ∧ KVflat blks := by
  classical
  rw [k_accepts yo hs hlin hes]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, l, on, a, sl, rfl, hphi, hrest⟩
    refine ⟨(true, c) :: l, by simp, (kvflat_cons c l).mpr ?_⟩
    rw [phiK_iff _ _ _ hs.mem] at hphi
    obtain ⟨hc, -, hst, hon, ha⟩ := hphi
    rw [krest_iff hs.mem] at hrest
    refine ⟨sl, hc, hst rfl rfl, ?_⟩
    have e1 : on = decide (AllOnes c) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact hon
    have e2 : a = decide (WTAcc sl) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; simpa using ha
    rw [← e1, ← e2]; exact hrest
  · rintro ⟨blks, rfl, hv⟩
    rcases blks with _ | ⟨⟨h, c⟩, l⟩
    · obtain ⟨T, h0, -⟩ := hv; simp at h0
    · cases h
      · obtain ⟨T, -, h0, -⟩ := hv; simp at h0
      · obtain ⟨t, hc, hst, hk⟩ := (kvflat_cons c l).mp hv
        refine ⟨c, l, decide (AllOnes c), decide (WTAcc t), t, by simp, ?_, ?_⟩
        · rw [phiK_iff _ _ _ hs.mem]
          exact ⟨hc, (fun h => absurd h (by decide)), (fun _ _ => hst), (by simp), (by simp)⟩
        · rw [krest_iff hs.mem]; exact hk

end Proof
