import Proof.MainF3

/-!
# The conversion phase: from binary timestamps to a time point

The query timestamp `ℓ` and the first timestamp `l` are written in binary, as
differences `ℓ = c - d` and `l = a - b`. The walk computes the time point of index
`ℓ - l = (c + b) - (a + d)` by Horner's scheme with signed digits
`c_i + b_i - a_i - d_i ∈ [-2, 2]`, from the most significant position down, keeping the
current value (in `[-1, n - 1]`, where `n` is the number of time points) as a time point;
doubling is a walk of two registers along the time points.
-/

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

set_option autoImplicit false

variable {q : Param}

/-! ## The numbers -/

section Numbers

variable {A : Type} [(L q).Structure A] [Finite A]

/-- The number written by a unary relation. -/
noncomputable def nv (r : Rel q 1) : ℕ := bval (q := q) (Rel1 (q := q) (A := A) r)

open Classical in
/-- The signed digit at a position. -/
noncomputable def dig (p : A) : ℤ :=
  (if Rel1 (q := q) .nowPos p then 1 else 0) + (if Rel1 (q := q) .startNeg p then 1 else 0) -
    (if Rel1 (q := q) .startPos p then 1 else 0) - (if Rel1 (q := q) .nowNeg p then 1 else 0)

variable (A) in
/-- The value of the digits at the positions of rank at least `r`. -/
noncomputable def Pre (r : ℕ) : ℤ :=
  ((nv (A := A) (q := q) .nowPos / 2 ^ r + nv (A := A) (q := q) .startNeg / 2 ^ r : ℕ) : ℤ) -
    ((nv (A := A) (q := q) .startPos / 2 ^ r + nv (A := A) (q := q) .nowNeg / 2 ^ r : ℕ) : ℤ)

theorem dig_bounds (p : A) : -2 ≤ dig (q := q) p ∧ dig (q := q) p ≤ 2 := by
  unfold dig
  split_ifs <;> omega

theorem div_two_pow (x r : ℕ) : x / 2 ^ r = 2 * (x / 2 ^ (r + 1)) + (x / 2 ^ r) % 2 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega

variable (hW : WF q A)
include hW

open Classical in
theorem mod_bit (r : Rel q 1) {p : A} (hp : Rel1 (q := q) .pos p) :
    ((nv (A := A) (q := q) r / 2 ^ posRank q A p) % 2 : ℕ) = if Rel1 (q := q) r p then 1 else 0 := by
  classical
  have h := bitVal_iff hW (bitVal_bval (q := q) (Rel1 (q := q) r)) hp
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at h
  unfold nv
  split_ifs with hr
  · exact h.mpr hr
  · have := Nat.mod_two_eq_zero_or_one (bval (q := q) (Rel1 (q := q) (A := A) r) / 2 ^ posRank q A p)
    have := mt h.mp hr
    omega

theorem pre_succ {p : A} (hp : Rel1 (q := q) .pos p) :
    Pre (q := q) A (posRank q A p) = 2 * Pre (q := q) A (posRank q A p + 1) + dig (q := q) p := by
  have e1 := div_two_pow (nv (A := A) (q := q) .nowPos) (posRank q A p)
  have e2 := div_two_pow (nv (A := A) (q := q) .startNeg) (posRank q A p)
  have e3 := div_two_pow (nv (A := A) (q := q) .startPos) (posRank q A p)
  have e4 := div_two_pow (nv (A := A) (q := q) .nowNeg) (posRank q A p)
  rw [mod_bit hW _ hp] at e1 e2 e3 e4
  unfold Pre dig
  generalize nv (A := A) (q := q) .nowPos / 2 ^ posRank q A p = a1 at e1 ⊢
  generalize nv (A := A) (q := q) .nowPos / 2 ^ (posRank q A p + 1) = a2 at e1 ⊢
  generalize nv (A := A) (q := q) .startNeg / 2 ^ posRank q A p = b1 at e2 ⊢
  generalize nv (A := A) (q := q) .startNeg / 2 ^ (posRank q A p + 1) = b2 at e2 ⊢
  generalize nv (A := A) (q := q) .startPos / 2 ^ posRank q A p = c1 at e3 ⊢
  generalize nv (A := A) (q := q) .startPos / 2 ^ (posRank q A p + 1) = c2 at e3 ⊢
  generalize nv (A := A) (q := q) .nowNeg / 2 ^ posRank q A p = d1 at e4 ⊢
  generalize nv (A := A) (q := q) .nowNeg / 2 ^ (posRank q A p + 1) = d2 at e4 ⊢
  split_ifs at e1 e2 e3 e4 ⊢ <;> omega

theorem pre_top : Pre (q := q) A (cnt (Rel1 (q := q) (A := A) .pos)) = 0 := by
  unfold Pre nv
  rw [Nat.div_eq_of_lt (bitVal_lt hW (bitVal_bval _)), Nat.div_eq_of_lt (bitVal_lt hW (bitVal_bval _)),
    Nat.div_eq_of_lt (bitVal_lt hW (bitVal_bval _)), Nat.div_eq_of_lt (bitVal_lt hW (bitVal_bval _))]
  simp

omit hW in
theorem pre_zero {I : Instance} (hI : Presents q A I) :
    Pre (q := q) A 0 = I.time - I.db.start := by
  obtain ⟨a, b, ha, hb, hs⟩ := hI.start
  obtain ⟨c, d, hc, hd, ht⟩ := hI.time
  unfold Pre nv
  rw [(bitVal_bval _).unique ha, (bitVal_bval _).unique hb, (bitVal_bval _).unique hc,
    (bitVal_bval _).unique hd, hs, ht]
  simp only [pow_zero, Nat.div_one]
  push_cast
  ring

theorem pre_range {p : A} (hp : Rel1 (q := q) .pos p) (hn : 2 ≤ tmCount q A)
    (h : ¬ (-1 ≤ Pre (q := q) A (posRank q A p + 1) ∧
      Pre (q := q) A (posRank q A p + 1) ≤ tmCount q A - 1)) :
    ¬ (-1 ≤ Pre (q := q) A (posRank q A p) ∧ Pre (q := q) A (posRank q A p) ≤ tmCount q A - 1) := by
  rw [pre_succ hW hp]
  have := dig_bounds (q := q) p
  have hn' : (2 : ℤ) ≤ tmCount q A := by exact_mod_cast hn
  omega

end Numbers

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

set_option autoImplicit false

variable {q : Param}

/-! ## Formulas -/

section Formulas

variable {α : Type}

/-- `y` is the position right below the position `x`. -/
noncomputable def posPredF (x y : α) : (Lq q).Formula α :=
  r1F .pos x ⊓ r1F .pos y ⊓ r2F .posLt y x ⊓
    all1 (∼ (r2F .posLt (some y) none ⊓ r2F .posLt none (some x)))

/-- `x` is the lowest position. -/
noncomputable def posMinF (x : α) : (Lq q).Formula α :=
  r1F .pos x ⊓ all1 (∼ (r2F .posLt none (some x)))

/-- `x` is the highest position. -/
noncomputable def posMaxF (x : α) : (Lq q).Formula α :=
  r1F .pos x ⊓ all1 (∼ (r2F .posLt (some x) none))

/-- There is no position. -/
noncomputable def noPosF : (Lq q).Formula α := all1 (∼ (r1F .pos none))

/-- A literal. -/
noncomputable def litF (b : Bool) (r : Rel q 1) (p : α) : (Lq q).Formula α :=
  if b then r1F r p else ∼ (r1F r p)

/-- The value of a Boolean digit. -/
def bv (b : Bool) : ℤ := if b then 1 else 0

/-- The signed digit at `p` is `e`. -/
noncomputable def digitF (e : ℤ) (p : α) : (Lq q).Formula α :=
  Formula.iSup fun b : Bool × Bool × Bool × Bool =>
    ifF (bv b.1 + bv b.2.1 - bv b.2.2.1 - bv b.2.2.2 = e)
      (litF b.1 .nowPos p ⊓ litF b.2.1 .startNeg p ⊓ litF b.2.2.1 .startPos p ⊓
        litF b.2.2.2 .nowNeg p)

/-- The exit of the doubling loop: the new value is `index y + δ + e`, where `e` is the digit
at the current position; it is held by the time register of the next node, or (if `neg`)
it is `-1`. -/
noncomputable def exitF (δ : Fin 3) (neg : Bool) (s s' : Slot q → α) : (Lq q).Formula α :=
  Formula.iSup fun e : Fin 5 => digitF ((e : ℤ) - 2) (s pS) ⊓
    if neg then ex1 (firstF none ⊓ distF ((δ : ℤ) + e - 2 + 1) (some (s yS)) none)
    else distF ((δ : ℤ) + e - 2) (s yS) (s' tS)

/-- The step formula of the conversion phase. -/
noncomputable def convStepF (cm cm' : CM) (s s' : Slot q → α) : (Lq q).Formula α :=
  match cm, cm' with
  | .H true, .H false => digitF 2 (s pS) ⊓ posPredF (s pS) (s' pS) ⊓ firstF (s' tS)
  | .H true, .Done => digitF 2 (s pS) ⊓ posMinF (s pS) ⊓ firstF (s' tS)
  | .H true, .H true => digitF 1 (s pS) ⊓ posPredF (s pS) (s' pS)
  | .H false, .Dbl δ => ifF (δ = 0) (r1F .pos (s pS) ⊓ eqF (s' pS) (s pS) ⊓
      eqF (s' tS) (s tS) ⊓ firstF (s' uS) ⊓ eqF (s' yS) (s tS))
  | .Dbl δ, .Dbl δ' => ∼ (eqF (s uS) (s tS)) ⊓ tmSuccF (s uS) (s' uS) ⊓ eqF (s' pS) (s pS) ⊓
      eqF (s' tS) (s tS) ⊓
      (ifF (δ' = δ) (∼ (lastF (s yS)) ⊓ tmSuccF (s yS) (s' yS)) ⊔
        ifF ((δ' : ℕ) = δ + 1) (lastF (s yS) ⊓ eqF (s' yS) (s yS)))
  | .Dbl δ, .H b => eqF (s uS) (s tS) ⊓ exitF δ b s s' ⊓ posPredF (s pS) (s' pS)
  | .Dbl δ, .Done => eqF (s uS) (s tS) ⊓ exitF δ false s s' ⊓ posMinF (s pS)
  | _, _ => ⊥

end Formulas

/-! ## Realization -/

section Realize

variable {α : Type} {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A] {v : α → A}
variable (hW : WF q A)
include hW

theorem realize_posPredF (x y : α) : (posPredF (q := q) x y).Realize v ↔
    Rel1 (q := q) .pos (v x) ∧ Rel1 (q := q) .pos (v y) ∧ posRank q A (v x) = posRank q A (v y) + 1 := by
  simp only [posPredF, Formula.realize_inf, realize_r1F, realize_r2F, realize_all1,
    Formula.realize_not, elim_none, elim_some]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hno⟩
    exact ⟨hx, hy, (hW.posOrd.rk_succ_iff hy hx).mpr ⟨hxy, fun z hz => hno z hz⟩⟩
  · rintro ⟨hx, hy, he⟩
    obtain ⟨hxy, hno⟩ := (hW.posOrd.rk_succ_iff hy hx).mp he
    exact ⟨⟨⟨hx, hy⟩, hxy⟩, fun z hz => hno z hz⟩

theorem realize_posMinF (x : α) : (posMinF (q := q) x).Realize v ↔
    Rel1 (q := q) .pos (v x) ∧ posRank q A (v x) = 0 := by
  simp only [posMinF, Formula.realize_inf, realize_r1F, realize_all1, Formula.realize_not,
    realize_r2F, elim_none, elim_some]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, (hW.posOrd.rk_zero_iff h).mpr h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, (hW.posOrd.rk_zero_iff h).mp h'⟩

theorem realize_posMaxF (x : α) : (posMaxF (q := q) x).Realize v ↔
    Rel1 (q := q) .pos (v x) ∧ posRank q A (v x) + 1 = cnt (Rel1 (q := q) (A := A) .pos) := by
  simp only [posMaxF, Formula.realize_inf, realize_r1F, realize_all1, Formula.realize_not,
    realize_r2F, elim_none, elim_some]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, (hW.posOrd.rk_last_iff h).mpr h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, (hW.posOrd.rk_last_iff h).mp h'⟩

omit hW in
theorem realize_noPosF : (noPosF (q := q) (α := α)).Realize v ↔ ∀ a : A, ¬ Rel1 (q := q) .pos a := by
  simp [noPosF]

omit hW in
theorem realize_litF (b : Bool) (r : Rel q 1) (p : α) :
    (litF b r p).Realize v ↔ (Rel1 (q := q) r (v p) ↔ b = true) := by
  cases b <;> simp [litF]

omit hW in
theorem realize_digitF (e : ℤ) (p : α) : (digitF (q := q) e p).Realize v ↔ dig (q := q) (v p) = e := by
  classical
  simp only [digitF, Formula.realize_iSup, realize_ifF, Formula.realize_inf, realize_litF,
    Prod.exists]
  constructor
  · rintro ⟨b1, b2, b3, b4, he, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    rw [← he]
    unfold dig bv
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp_all
  · intro he
    refine ⟨decide (Rel1 (q := q) .nowPos (v p)), decide (Rel1 (q := q) .startNeg (v p)),
      decide (Rel1 (q := q) .startPos (v p)), decide (Rel1 (q := q) .nowNeg (v p)), ?_, ?_⟩
    · rw [← he]; unfold dig bv; simp only [decide_eq_true_eq]
    · simp

end Realize

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity

set_option autoImplicit false

variable {q : Param}

section Inv

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A]

/-- The invariant of the conversion phase. -/
def InvC (cm : CM) (X : Slot q → A) : Prop :=
  match cm with
  | .H true => Rel1 (q := q) .pos (X pS) ∧ Pre (q := q) A (posRank q A (X pS) + 1) = -1
  | .H false => Rel1 (q := q) .pos (X pS) ∧ Rel1 (q := q) .tm (X tS) ∧
      Pre (q := q) A (posRank q A (X pS) + 1) = tix (q := q) (X tS)
  | .Dbl δ => Rel1 (q := q) .pos (X pS) ∧ Rel1 (q := q) .tm (X tS) ∧ Rel1 (q := q) .tm (X uS) ∧
      Rel1 (q := q) .tm (X yS) ∧ Pre (q := q) A (posRank q A (X pS) + 1) = tix (q := q) (X tS) ∧
      tix (q := q) (X yS) + (δ : ℤ) = tix (q := q) (X tS) + tix (q := q) (X uS) ∧
      ((δ : ℕ) = 0 ∨ tmIndex q A (X yS) + 1 = tmCount q A) ∧ tix (q := q) (X uS) ≤ tix (q := q) (X tS)
  | .Done => Rel1 (q := q) .tm (X tS) ∧ Pre (q := q) A 0 = tix (q := q) (X tS)

variable (hW : WF q A)
include hW

theorem realize_exitF (δ : Fin 3) (b : Bool) (X Y : Slot q → A) (hy : Rel1 (q := q) .tm (X yS)) :
    (exitF δ b Sum.inl Sum.inr).Realize (Sum.elim X Y) ↔
      if b then tix (q := q) (X yS) + δ + dig (q := q) (X pS) = -1
      else Rel1 (q := q) .tm (Y tS) ∧
        tix (q := q) (Y tS) = tix (q := q) (X yS) + δ + dig (q := q) (X pS) := by
  have hdb := dig_bounds (q := q) (X pS)
  simp only [exitF, Formula.realize_iSup, Formula.realize_inf, realize_digitF, Sum.elim_inl,
    Sum.elim_inr]
  cases b
  · simp only [Bool.false_eq_true, if_false, realize_distF hW, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨e, he, -, h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(dig (q := q) (X pS) + 2).toNat, by omega⟩, by simp; omega, hy, h1, by simp; omega⟩
  · simp only [↓reduceIte, realize_ex1, Formula.realize_inf, realize_firstF hW, realize_distF hW,
      elim_none, elim_some, Sum.elim_inl]
    constructor
    · rintro ⟨e, he, t0, ⟨-, h0⟩, -, -, h⟩
      simp only [tix] at h ⊢
      omega
    · intro h
      obtain ⟨t0, ht0, hi0⟩ := exists_tm_of hW (q := q) (A := A) (i := 0) le_rfl
        (by have := tix_lt hW hy; have := tix_nonneg (q := q) (X yS); omega)
      refine ⟨⟨(dig (q := q) (X pS) + 2).toNat, by omega⟩, by simp; omega, t0,
        ⟨ht0, by simp only [tix] at hi0; omega⟩, hy, ht0, ?_⟩
      simp only [tix] at hi0 h ⊢
      omega

theorem conv_sound (cm cm' : CM) (X Y : Slot q → A) (hX : InvC cm X)
    (h : (convStepF cm cm' Sum.inl Sum.inr).Realize (Sum.elim X Y)) : InvC cm' Y := by
  cases cm with
  | H b =>
    cases b with
    | true =>
      obtain ⟨hp, hpre⟩ := hX
      have hs := pre_succ hW hp
      cases cm' with
      | H b' =>
        cases b' with
        | true =>
          simp only [convStepF, Formula.realize_inf, realize_digitF, realize_posPredF hW,
            Sum.elim_inl, Sum.elim_inr] at h
          obtain ⟨hd, -, hp', hr⟩ := h
          refine ⟨hp', ?_⟩
          rw [← hr, hs, hpre, hd]; norm_num
        | false =>
          simp only [convStepF, Formula.realize_inf, realize_digitF, realize_posPredF hW,
            realize_firstF hW, Sum.elim_inl, Sum.elim_inr] at h
          obtain ⟨⟨hd, -, hp', hr⟩, ht, h0⟩ := h
          refine ⟨hp', ht, ?_⟩
          rw [← hr, hs, hpre, hd]; simp [tix, h0]
      | Dbl δ => simp [convStepF] at h
      | Done =>
        simp only [convStepF, Formula.realize_inf, realize_digitF, realize_posMinF hW,
          realize_firstF hW, Sum.elim_inl, Sum.elim_inr] at h
        obtain ⟨⟨hd, -, hr⟩, ht, h0⟩ := h
        refine ⟨ht, ?_⟩
        rw [← hr, hs, hpre, hd]; simp [tix, h0]
    | false =>
      obtain ⟨hp, ht, hpre⟩ := hX
      cases cm' with
      | H b' => cases b' <;> simp [convStepF] at h
      | Dbl δ =>
        simp only [convStepF, realize_ifF, Formula.realize_inf, realize_r1F, realize_eqF,
          realize_firstF hW, Sum.elim_inl, Sum.elim_inr] at h
        obtain ⟨rfl, ⟨⟨⟨⟨-, e1⟩, e2⟩, hu, h0⟩, e3⟩⟩ := h
        refine ⟨e1 ▸ hp, e2 ▸ ht, hu, e3 ▸ ht, by rw [e1, e2]; exact hpre, ?_, Or.inl rfl, ?_⟩
        · rw [e3, e2]; simp [tix, h0]
        · rw [e2]; simp [tix, h0]
      | Done => simp [convStepF] at h
  | Dbl δ =>
    obtain ⟨hp, ht, hu, hy, hpre, hsum, hov, hle⟩ := hX
    have hs := pre_succ hW hp
    cases cm' with
    | H b =>
      simp only [convStepF, Formula.realize_inf, realize_eqF, realize_posPredF hW,
        realize_exitF hW δ b X Y hy, Sum.elim_inl, Sum.elim_inr] at h
      obtain ⟨⟨hut, hex⟩, -, hp', hr⟩ := h
      rw [hut] at hsum
      cases b with
      | true =>
        simp only [if_true] at hex
        refine ⟨hp', ?_⟩
        rw [← hr, hs, hpre]; omega
      | false =>
        simp only [Bool.false_eq_true, if_false] at hex
        refine ⟨hp', hex.1, ?_⟩
        rw [← hr, hs, hpre, hex.2]; omega
    | Dbl δ' =>
      simp only [convStepF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
        realize_eqF, realize_tmSuccF hW, realize_ifF, realize_lastF hW, Sum.elim_inl,
        Sum.elim_inr] at h
      obtain ⟨⟨⟨⟨hne, -, hu', hsu⟩, ep⟩, et⟩, hc⟩ := h
      have hlt : tix (q := q) (X uS) < tix (q := q) (X tS) := by
        rcases lt_or_eq_of_le hle with h' | h'
        · exact h'
        · exact absurd (hW.tmOrd.rk_inj hu ht (by simp only [tix] at h'; exact_mod_cast h')) hne
      rcases hc with ⟨hδ', hnl, -, hy', hsy⟩ | ⟨hδ, ⟨-, hl⟩, ey⟩
      · rw [hδ']
        have hδ0 : (δ : ℕ) = 0 := by
          rcases hov with h' | h'
          · exact h'
          · exact absurd ⟨hy, h'⟩ hnl
        refine ⟨ep ▸ hp, et ▸ ht, hu', hy', by rw [ep, et]; exact hpre, ?_, Or.inl hδ0, ?_⟩
        · rw [et]; simp only [tix] at hsum hlt ⊢; rw [hsy, hsu]; push_cast; omega
        · rw [et]; simp only [tix] at hlt ⊢; rw [hsu]; push_cast; omega
      · refine ⟨ep ▸ hp, et ▸ ht, hu', ey ▸ hy, by rw [ep, et]; exact hpre, ?_, Or.inr (ey ▸ hl), ?_⟩
        · rw [et, ey]; simp only [tix] at hsum hlt ⊢; rw [hsu, hδ]; push_cast; omega
        · rw [et]; simp only [tix] at hlt ⊢; rw [hsu]; push_cast; omega
    | Done =>
      simp only [convStepF, Formula.realize_inf, realize_eqF, realize_posMinF hW,
        realize_exitF hW δ false X Y hy, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
        if_false] at h
      obtain ⟨⟨hut, hex⟩, -, hr⟩ := h
      rw [hut] at hsum
      refine ⟨hex.1, ?_⟩
      have := hs
      rw [hr] at this hpre
      rw [this, hpre, hex.2]; omega
  | Done => cases cm' <;> simp [convStepF] at h

end Inv

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

variable {q : Param}

section Complete

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A]

/-- A node of the conversion phase, from its four registers. -/
def mkC (t p u y : A) : Slot q → A := Sum.elim (fun _ => t) (Sum.elim (fun _ => t) ![t, p, u, y])

@[simp] theorem mkC_t (t p u y : A) : mkC (q := q) t p u y tS = t := rfl
@[simp] theorem mkC_p (t p u y : A) : mkC (q := q) t p u y pS = p := rfl
@[simp] theorem mkC_u (t p u y : A) : mkC (q := q) t p u y uS = u := rfl
@[simp] theorem mkC_y (t p u y : A) : mkC (q := q) t p u y yS = y := rfl

/-- One step of the conversion phase. -/
def CStep (a b : CM × (Slot q → A)) : Prop :=
  (convStepF a.1 b.1 Sum.inl Sum.inr).Realize (Sum.elim a.2 b.2)

variable (hW : WF q A)
include hW

theorem dbl_loop (p x t0 : A) (hx : Rel1 (q := q) .tm x)
    (hX2 : 2 * tix (q := q) x ≤ tmCount q A + 1) (ht0 : Rel1 (q := q) .tm t0 ∧ tmIndex q A t0 = 0) :
    ∀ j : ℕ, (j : ℤ) ≤ tix (q := q) x → ∃ (δ : Fin 3) (u y : A), Rel1 (q := q) .tm u ∧
      tix (q := q) u = j ∧ Rel1 (q := q) .tm y ∧ tix (q := q) y + δ = tix (q := q) x + j ∧
      ReflTransGen CStep (CM.Dbl 0, mkC (q := q) x p t0 x) (CM.Dbl δ, mkC (q := q) x p u y) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨0, t0, x, ht0.1, by simp [tix, ht0.2], hx, by simp, ReflTransGen.refl⟩
  | succ j ih =>
    intro hj
    obtain ⟨δ, u, y, hu, hui, hy, hsum, hr⟩ := ih (by omega)
    have hxn := tix_lt hW hx
    have hyn := tix_lt hW hy
    have hy0 := tix_nonneg (q := q) y
    obtain ⟨u', hu', hu'i⟩ := exists_tm_of hW (i := (j : ℤ) + 1) (by omega) (by push_cast at hj; omega)
    have hne : u ≠ x := fun h => by rw [h] at hui; push_cast at hj; omega
    have hsu : ∀ y₁ y₂ : A, (tmSuccF (q := q) (Sum.inl uS) (Sum.inr uS)).Realize
        (Sum.elim (mkC (q := q) x p u y₁) (mkC (q := q) x p u' y₂)) := by
      intro y₁ y₂
      rw [realize_tmSuccF hW]
      simp only [Sum.elim_inl, Sum.elim_inr, mkC_u]
      exact ⟨hu, hu', by simp only [tix] at hui hu'i; omega⟩
    by_cases hl : tix (q := q) y + 1 < tmCount q A
    · obtain ⟨y', hy', hy'i⟩ := exists_tm_of hW (i := tix (q := q) y + 1) (by omega) hl
      refine ⟨δ, u', y', hu', hu'i, hy', by rw [hy'i]; push_cast; omega, hr.tail ?_⟩
      simp only [CStep, convStepF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
        realize_eqF, realize_ifF, realize_lastF hW, Sum.elim_inl, Sum.elim_inr, mkC_t, mkC_p,
        mkC_u, mkC_y]
      refine ⟨⟨⟨⟨hne, hsu _ _⟩, by trivial⟩, by trivial⟩,
        Or.inl ⟨by trivial, fun h => by simp only [tix] at hl; omega, ?_⟩⟩
      · rw [realize_tmSuccF hW]
        simp only [Sum.elim_inl, Sum.elim_inr, mkC_y]
        exact ⟨hy, hy', by simp only [tix] at hy'i; omega⟩
    · have hlast : tix (q := q) y + 1 = tmCount q A := by omega
      have hδ : (δ : ℕ) + 1 < 3 := by have := δ.isLt; push_cast at hj; omega
      refine ⟨⟨δ + 1, hδ⟩, u', y, hu', hu'i, hy, by push_cast; omega, hr.tail ?_⟩
      simp only [CStep, convStepF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
        realize_eqF, realize_ifF, realize_lastF hW, Sum.elim_inl, Sum.elim_inr, mkC_t, mkC_p,
        mkC_u, mkC_y]
      exact ⟨⟨⟨⟨hne, hsu _ _⟩, by trivial⟩, by trivial⟩,
        Or.inr ⟨by trivial, ⟨hy, by simp only [tix] at hlast; omega⟩, by trivial⟩⟩

theorem range_all (hn : 2 ≤ tmCount q A) (h0 : 0 ≤ Pre (q := q) A 0)
    (h1 : Pre (q := q) A 0 < tmCount q A) :
    ∀ r ≤ cnt (Rel1 (q := q) (A := A) .pos),
      -1 ≤ Pre (q := q) A r ∧ Pre (q := q) A r ≤ tmCount q A - 1 := by
  intro r hr
  by_contra hc
  have key : ∀ r ≤ cnt (Rel1 (q := q) (A := A) .pos),
      ¬ (-1 ≤ Pre (q := q) A r ∧ Pre (q := q) A r ≤ tmCount q A - 1) →
      ¬ (-1 ≤ Pre (q := q) A 0 ∧ Pre (q := q) A 0 ≤ tmCount q A - 1) := by
    intro r
    induction r with
    | zero => exact fun _ h => h
    | succ r ih =>
      intro hr' hc'
      obtain ⟨p, hp, hpr⟩ := hW.posOrd.exists_rk (i := r) (by omega)
      have : posRank q A p = r := hpr
      have := pre_range hW hp hn (by rw [this]; exact hc')
      rw [show posRank q A p = r from hpr] at this
      exact ih (by omega) this
  exact key r hr hc ⟨by omega, by omega⟩

/-- Processing one position. -/
theorem process (p x t0 : A) (hp : Rel1 (q := q) .pos p) (ht0 : Rel1 (q := q) .tm t0 ∧ tmIndex q A t0 = 0)
    (hn : 2 ≤ tmCount q A)
    (hv : -1 ≤ Pre (q := q) A (posRank q A p + 1) ∧ Pre (q := q) A (posRank q A p + 1) ≤ tmCount q A - 1)
    (hv' : -1 ≤ Pre (q := q) A (posRank q A p) ∧ Pre (q := q) A (posRank q A p) ≤ tmCount q A - 1)
    (hx : 0 ≤ Pre (q := q) A (posRank q A p + 1) →
      Rel1 (q := q) .tm x ∧ tix (q := q) x = Pre (q := q) A (posRank q A p + 1))
    (cm' : CM) (p' : A)
    (hcm' : (cm' = .H (decide (Pre (q := q) A (posRank q A p) < 0)) ∧ Rel1 (q := q) .pos p' ∧
        posRank q A p = posRank q A p' + 1) ∨
      (cm' = .Done ∧ posRank q A p = 0 ∧ 0 ≤ Pre (q := q) A 0)) :
    ∃ x', (0 ≤ Pre (q := q) A (posRank q A p) →
        Rel1 (q := q) .tm x' ∧ tix (q := q) x' = Pre (q := q) A (posRank q A p)) ∧
      ReflTransGen CStep
        (CM.H (decide (Pre (q := q) A (posRank q A p + 1) < 0)), mkC (q := q) x p t0 t0)
        (cm', mkC (q := q) x' p' t0 t0) := by
  have hs := pre_succ hW hp
  have hdb := dig_bounds (q := q) p
  set P1 := Pre (q := q) A (posRank q A p + 1) with hP1
  set P0 := Pre (q := q) A (posRank q A p) with hP0
  have hnz : (2 : ℤ) ≤ tmCount q A := by exact_mod_cast hn
  -- the target of an exit, from a value
  have target : ∀ (w : ℤ), w = P0 → ∃ x' : A, (0 ≤ P0 → Rel1 (q := q) .tm x' ∧ tix (q := q) x' = P0) ∧
      (0 ≤ w → Rel1 (q := q) .tm x' ∧ tix (q := q) x' = w) := by
    intro w hw
    by_cases h0 : 0 ≤ P0
    · obtain ⟨x', hx', hx'i⟩ := exists_tm_of hW (i := P0) h0 (by omega)
      exact ⟨x', fun _ => ⟨hx', hx'i⟩, fun _ => ⟨hx', by omega⟩⟩
    · exact ⟨t0, fun h => absurd h h0, fun h => absurd (hw ▸ h) h0⟩
  obtain ⟨x', hx'1, -⟩ := target P0 rfl
  refine ⟨x', hx'1, ?_⟩
  by_cases hneg : P1 < 0
  · -- value -1: one step
    have hP1v : P1 = -1 := by omega
    have hdig : dig (q := q) p = P0 + 2 := by rw [hs] at hP0; omega
    simp only [hneg, decide_true]
    rcases hcm' with ⟨rfl, hp', hrk⟩ | ⟨rfl, hrk, hpos⟩
    · by_cases h0 : 0 ≤ P0
      · have hP00 : P0 = 0 := by rw [hs] at hP0; omega
        have hd2 : dig (q := q) p = 2 := by omega
        have hx'0 := hx'1 h0
        simp only [show ¬ P0 < 0 by omega, decide_false]
        apply ReflTransGen.single
        simp only [CStep, convStepF, Formula.realize_inf, realize_digitF, realize_posPredF hW,
          realize_firstF hW, Sum.elim_inl, Sum.elim_inr, mkC_t, mkC_p]
        exact ⟨⟨hd2, hp, hp', hrk⟩, hx'0.1, by simp only [tix] at hx'0; omega⟩
      · have hd1 : dig (q := q) p = 1 := by rw [hs] at hP0; omega
        simp only [show P0 < 0 by omega, decide_true]
        apply ReflTransGen.single
        simp only [CStep, convStepF, Formula.realize_inf, realize_digitF, realize_posPredF hW,
          Sum.elim_inl, Sum.elim_inr, mkC_p]
        exact ⟨hd1, hp, hp', hrk⟩
    · have hP00 : P0 = 0 := by
        have : P0 = Pre (q := q) A 0 := by rw [hP0, hrk]
        rw [hs] at hP0; omega
      have hd2 : dig (q := q) p = 2 := by omega
      have hx'0 := hx'1 (by omega)
      apply ReflTransGen.single
      simp only [CStep, convStepF, Formula.realize_inf, realize_digitF, realize_posMinF hW,
        realize_firstF hW, Sum.elim_inl, Sum.elim_inr, mkC_t, mkC_p]
      exact ⟨⟨hd2, hp, hrk⟩, hx'0.1, by simp only [tix] at hx'0; omega⟩
  · -- nonnegative value: doubling
    have hP1n : 0 ≤ P1 := by omega
    obtain ⟨hxt, hxi⟩ := hx hP1n
    simp only [hneg, decide_false]
    have hX2 : 2 * tix (q := q) x ≤ tmCount q A + 1 := by rw [hxi]; omega
    obtain ⟨δ, u, y, hu, hui, hy, hsum, hr⟩ := dbl_loop hW p x t0 hxt hX2 ht0 (tix (q := q) x).toNat
      (by omega)
    have hux : u = x := hW.tmOrd.rk_inj hu hxt (by
      have : tix (q := q) u = tix (q := q) x := by rw [hui]; omega
      simp only [tix] at this; exact_mod_cast this)
    subst hux
    have hstart : CStep (q := q) (CM.H false, mkC (q := q) u p t0 t0) (CM.Dbl 0, mkC (q := q) u p t0 u) := by
      simp only [CStep, convStepF, realize_ifF, Formula.realize_inf, realize_r1F, realize_eqF,
        realize_firstF hW, Sum.elim_inl, Sum.elim_inr, mkC_t, mkC_p, mkC_u, mkC_y]
      exact ⟨by trivial, ⟨⟨⟨⟨hp, by trivial⟩, by trivial⟩, ht0⟩, by trivial⟩⟩
    refine (ReflTransGen.head hstart hr).tail ?_
    have hval : tix (q := q) y + δ + dig (q := q) p = P0 := by
      rw [hs, ← hxi]; push_cast at hsum; omega
    rcases hcm' with ⟨rfl, hp', hrk⟩ | ⟨rfl, hrk, hpos⟩
    · by_cases h0 : 0 ≤ P0
      · simp only [show ¬ P0 < 0 by omega, decide_false]
        have hx'0 := hx'1 h0
        simp only [CStep, convStepF, Formula.realize_inf, realize_eqF, realize_posPredF hW,
          realize_exitF hW δ false (mkC (q := q) u p u y) (mkC (q := q) x' p' t0 t0) hy, Sum.elim_inl, Sum.elim_inr, mkC_t, mkC_p, mkC_u, mkC_y,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨by trivial, hx'0.1, by rw [hx'0.2]; omega⟩, hp, hp', hrk⟩
      · simp only [show P0 < 0 by omega, decide_true]
        simp only [CStep, convStepF, Formula.realize_inf, realize_eqF, realize_posPredF hW,
          realize_exitF hW δ true (mkC (q := q) u p u y) (mkC (q := q) x' p' t0 t0) hy, Sum.elim_inl, Sum.elim_inr, mkC_t, mkC_p, mkC_u, mkC_y,
          ↓reduceIte]
        exact ⟨⟨by trivial, by omega⟩, hp, hp', hrk⟩
    · have hx'0 := hx'1 (by rw [hP0, hrk]; exact hpos)
      simp only [CStep, convStepF, Formula.realize_inf, realize_eqF, realize_posMinF hW,
        realize_exitF hW δ false (mkC (q := q) u p u y) (mkC (q := q) x' p' t0 t0) hy, Sum.elim_inl, Sum.elim_inr, mkC_t, mkC_p, mkC_u, mkC_y,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨by trivial, hx'0.1, by rw [hx'0.2]; omega⟩, hp, hrk⟩

end Complete

end Proof

namespace Proof

open Spec Problem FirstOrder Language Structure DescriptiveComplexity Relation

set_option autoImplicit false

variable {q : Param}

section Reach

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Finite A] (hW : WF q A)
include hW

/-- **The conversion phase reaches the time point of index `Pre 0`**, when it exists. -/
theorem conv_reach (hn : 2 ≤ tmCount q A) (h0 : 0 ≤ Pre (q := q) A 0)
    (h1 : Pre (q := q) A 0 < tmCount q A) (t0 : A) (ht0 : Rel1 (q := q) .tm t0 ∧ tmIndex q A t0 = 0)
    (pmax : A) (hpm : Rel1 (q := q) .pos pmax ∧ posRank q A pmax + 1 = cnt (Rel1 (q := q) (A := A) .pos)) :
    ∃ x', Rel1 (q := q) .tm x' ∧ tix (q := q) x' = Pre (q := q) A 0 ∧
      ReflTransGen CStep (CM.H false, mkC (q := q) t0 pmax t0 t0) (CM.Done, mkC (q := q) x' t0 t0 t0) := by
  set w := cnt (Rel1 (q := q) (A := A) .pos) with hw
  have hrange := range_all hW hn h0 h1
  have hw1 : 1 ≤ w := by omega
  have step : ∀ i, i < w → ∃ p x : A, Rel1 (q := q) .pos p ∧ posRank q A p + 1 + i = w ∧
      (0 ≤ Pre (q := q) A (posRank q A p + 1) →
        Rel1 (q := q) .tm x ∧ tix (q := q) x = Pre (q := q) A (posRank q A p + 1)) ∧
      ReflTransGen CStep (CM.H false, mkC (q := q) t0 pmax t0 t0)
        (CM.H (decide (Pre (q := q) A (posRank q A p + 1) < 0)), mkC (q := q) x p t0 t0) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hpw : Pre (q := q) A (posRank q A pmax + 1) = 0 := by rw [hpm.2]; exact pre_top hW
      refine ⟨pmax, t0, hpm.1, by omega, fun _ => ⟨ht0.1, by rw [hpw]; simp [tix, ht0.2]⟩, ?_⟩
      rw [hpw]
      exact ReflTransGen.refl
    | succ i ih =>
      intro hi
      obtain ⟨p, x, hp, hpr, hx, hr⟩ := ih (by omega)
      obtain ⟨p', hp', hp'r⟩ := hW.posOrd.exists_rk (i := posRank q A p - 1) (by
        have := hW.posOrd.rk_lt_cnt hp; change posRank q A p < w at this; omega)
      have hrk : posRank q A p = posRank q A p' + 1 := by
        change posRank q A p' = _ at hp'r; omega
      obtain ⟨x', hx', hr'⟩ := process hW p x t0 hp ht0 hn (hrange _ (by omega)) (hrange _ (by omega))
        hx (CM.H (decide (Pre (q := q) A (posRank q A p) < 0))) p' (Or.inl ⟨rfl, hp', hrk⟩)
      refine ⟨p', x', hp', by omega, by rw [← hrk]; exact hx', ?_⟩
      rw [← hrk]
      exact hr.trans hr'
  obtain ⟨p, x, hp, hpr, hx, hr⟩ := step (w - 1) (by omega)
  have hp0 : posRank q A p = 0 := by omega
  obtain ⟨x', hx', hr'⟩ := process hW p x t0 hp ht0 hn (hrange _ (by omega)) (hrange _ (by omega))
    hx CM.Done t0 (Or.inr ⟨rfl, hp0, h0⟩)
  rw [hp0] at hx'
  obtain ⟨hx'1, hx'2⟩ := hx' h0
  exact ⟨x', hx'1, hx'2, hr.trans hr'⟩

end Reach

end Proof
