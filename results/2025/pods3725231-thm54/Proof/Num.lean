import Proof.WalkSem

/-!
# The bit-level conditions of the walk, as arithmetic
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

variable {A : Type} [L.Structure A] [Fintype A] (h : WFP A)
include h

open Classical

/-! ### Quantifiers over triples -/

theorem forall_triple (P : (Fin 3 → A) → Prop) :
    (∀ p, P p) ↔ ∀ i (hi : i < nA A ^ 3), P (unr3 i hi) := by
  constructor
  · intro hp i hi; exact hp _
  · intro hp p
    have := hp (r3 h p) (r3_lt h p)
    rwa [unr3_r3] at this

open Classical in
theorem bits3_unr3 (X : (Fin 3 → A) → Prop) {i : ℕ} (hi : i < nA A ^ 3) :
    bits3 X i = decide (X (unr3 i hi)) := by
  simp only [bits3]
  congr 1
  exact propext ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hi, hx⟩⟩

open Classical in
theorem bits3_eq_true {X : (Fin 3 → A) → Prop} {p : Fin 3 → A} :
    bits3 X (r3 h p) = true ↔ X p := by
  rw [bits3_r3 h]; exact decide_eq_true_iff

/-! ### Comparisons -/

theorem nlt_iff (X Y : (Fin 3 → A) → Prop) : NLt X Y ↔ num3 X < num3 Y := by
  rw [num3, num3, bv_lt_iff]
  constructor
  · rintro ⟨p, hx, hy, hq⟩
    refine ⟨r3 h p, r3_lt h p, ?_, (bits3_eq_true h).mpr hy, fun j hj hjn => ?_⟩
    · rw [bits3_r3 h]; exact decide_eq_false hx
    · rw [bits3_unr3 h X hjn, bits3_unr3 h Y hjn]
      have := hq (unr3 j hjn) ((lt3_iff h _ _).mpr (by rw [r3_unr3 h]; exact hj))
      exact decide_eq_decide.mpr this
  · rintro ⟨i, hi, hx, hy, hq⟩
    refine ⟨unr3 i hi, ?_, ?_, fun q hq' => ?_⟩
    · rw [bits3_unr3 h X hi] at hx; exact of_decide_eq_false hx
    · rw [bits3_unr3 h Y hi] at hy; exact of_decide_eq_true hy
    · rw [lt3_iff h, r3_unr3 h] at hq'
      have := hq (r3 h q) hq' (r3_lt h q)
      rw [bits3_r3 h, bits3_r3 h] at this
      exact decide_eq_decide.mp this

theorem neq_iff (X Y : (Fin 3 → A) → Prop) : NEq X Y ↔ num3 X = num3 Y := by
  rw [num3, num3, bv_eq_iff]
  constructor
  · intro hq i hi
    rw [bits3_unr3 h X hi, bits3_unr3 h Y hi]; exact decide_eq_decide.mpr (hq _)
  · intro hq p
    have := hq (r3 h p) (r3_lt h p)
    rw [bits3_r3 h, bits3_r3 h] at this
    exact decide_eq_decide.mp this

theorem nz_iff (X : (Fin 3 → A) → Prop) : NZ X ↔ num3 X = 0 := by
  have e : bv (nA A ^ 3) (fun _ => false) = 0 := by simp [bv]
  rw [num3, ← e, bv_eq_iff]
  constructor
  · intro hq i hi
    rw [bits3_unr3 h X hi]; exact decide_eq_false (hq _)
  · intro hq p hp
    have := hq (r3 h p) (r3_lt h p)
    rw [bits3_r3 h] at this
    exact absurd (decide_eq_true hp) (by rw [this]; simp)

/-- The signed value. -/
noncomputable def sval (s : Prop) (X : (Fin 3 → A) → Prop) : ℤ :=
  open Classical in if s then -(num3 X : ℤ) else num3 X

theorem slt_iff (sx sy : Prop) (X Y : (Fin 3 → A) → Prop) :
    SLt sx X sy Y ↔ sval sx X < sval sy Y := by
  classical
  simp only [SLt, sval, nz_iff h, nlt_iff h]
  by_cases hx : sx <;> by_cases hy : sy <;> simp [hx, hy] <;> omega

theorem seq_iff (sx sy : Prop) (X Y : (Fin 3 → A) → Prop) :
    SEq sx X sy Y ↔ sval sx X = sval sy Y := by
  classical
  simp only [SEq, sval, nz_iff h, neq_iff h]
  by_cases hx : sx <;> by_cases hy : sy <;> simp [hx, hy] <;> omega

theorem scmp_iff (c : Cmp) (sx sy : Prop) (X Y : (Fin 3 → A) → Prop) :
    SCmp c sx X sy Y ↔ c.holds (sval sx X : ℚ) (sval sy Y : ℚ) := by
  cases c
  · simp only [SCmp, Cmp.holds, seq_iff h]; exact_mod_cast Iff.rfl
  · simp only [SCmp, Cmp.holds, slt_iff h]; exact_mod_cast Iff.rfl
  · simp only [SCmp, Cmp.holds, slt_iff h, seq_iff h]
    rw [le_iff_lt_or_eq]; exact_mod_cast Iff.rfl
  · simp only [SCmp, Cmp.holds, slt_iff h, seq_iff h, ge_iff_le]
    rw [le_iff_lt_or_eq, eq_comm]; exact_mod_cast Iff.rfl
  · simp only [SCmp, Cmp.holds, slt_iff h, gt_iff_lt]; exact_mod_cast Iff.rfl

theorem ncmp_iff (c : Cmp) (X Y : (Fin 3 → A) → Prop) :
    NCmp c X Y ↔ c.holds (num3 X : ℚ) (num3 Y : ℚ) := by
  cases c
  · simp only [NCmp, Cmp.holds, neq_iff h]; exact_mod_cast Iff.rfl
  · simp only [NCmp, Cmp.holds, nlt_iff h]; exact_mod_cast Iff.rfl
  · simp only [NCmp, Cmp.holds, nlt_iff h, neq_iff h]
    rw [le_iff_lt_or_eq]; exact_mod_cast Iff.rfl
  · simp only [NCmp, Cmp.holds, nlt_iff h, neq_iff h, ge_iff_le]
    rw [le_iff_lt_or_eq, eq_comm]; exact_mod_cast Iff.rfl
  · simp only [NCmp, Cmp.holds, nlt_iff h, gt_iff_lt]; exact_mod_cast Iff.rfl

/-! ### Low and high parts -/

omit h in
theorem bv_split (n N : ℕ) (hN : N ≤ n) (x : ℕ → Bool) :
    bv n x = bv N x + 2 ^ N * bv (n - N) (fun i => x (i + N)) := by
  induction n with
  | zero => have : N = 0 := by omega
            subst this; simp [bv]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hN with e | hlt
    · rw [← e]; simp [bv]
    · rw [bv_succ, ih (by omega), show n + 1 - N = (n - N) + 1 by omega, bv_succ]
      rw [show n - N + N = n by omega]
      have : (2 : ℕ) ^ N * 2 ^ (n - N) = 2 ^ n := by rw [← pow_add]; congr 1; omega
      split_ifs <;> simp only [mul_add, add_zero] <;> rw [this] <;> ring

theorem nA_le : nA A ≤ nA A ^ 3 := by
  rcases Nat.eq_zero_or_pos (nA A) with h0 | h0
  · rw [h0]; simp
  · exact Nat.le_self_pow (by norm_num) _

theorem bits3_shift_low {X : (Fin 3 → A) → Prop} {i : ℕ} (hi : i < nA A) :
    bits3 (Lo X) i = bits3 X i := by
  have hi3 : i < nA A ^ 3 := lt_of_lt_of_le hi (nA_le h)
  rw [bits3_unr3 h _ hi3, bits3_unr3 h _ hi3]
  have hl : IsLow (unr3 i hi3) := (isLow_iff h _).mpr (by rw [r3_unr3 h hi3]; exact hi)
  simp only [Lo, hl, true_and]

theorem num3_lo (X : (Fin 3 → A) → Prop) : num3 (Lo X) = num3 X % 2 ^ nA A := by
  simp only [num3]
  rw [bv_split _ _ (nA_le h) (bits3 (Lo X)), bv_split _ _ (nA_le h) (bits3 X)]
  have e1 : bv (nA A ^ 3 - nA A) (fun i => bits3 (Lo X) (i + nA A)) = 0 := by
    have : bv (nA A ^ 3 - nA A) (fun _ => false) = 0 := by simp [bv]
    rw [← this]
    apply bv_congr
    intro i hi
    have hi3 : i + nA A < nA A ^ 3 := by omega
    rw [bits3_unr3 h _ hi3]
    apply decide_eq_false
    rintro ⟨hl, -⟩
    rw [isLow_iff h, r3_unr3 h hi3] at hl
    omega
  rw [e1, mul_zero, add_zero, bv_congr (fun i hi => bits3_shift_low h hi)]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bv_lt _ _)]

theorem num3_div (X : (Fin 3 → A) → Prop) :
    num3 X / 2 ^ nA A = bv (nA A ^ 3 - nA A) (fun i => bits3 X (i + nA A)) := by
  simp only [num3]
  rw [bv_split _ _ (nA_le h) (bits3 X)]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (bv_lt _ _), zero_add]

theorem hi_iff (X Y : (Fin 3 → A) → Prop) :
    (∀ p, ¬ IsLow p → (X p ↔ Y p)) ↔ num3 X / 2 ^ nA A = num3 Y / 2 ^ nA A := by
  rw [num3_div h, num3_div h, bv_eq_iff]
  constructor
  · intro hq i hi
    have hi3 : i + nA A < nA A ^ 3 := by omega
    rw [bits3_unr3 h _ hi3, bits3_unr3 h _ hi3]
    exact decide_eq_decide.mpr (hq _ (by rw [isLow_iff h, r3_unr3 h]; omega))
  · intro hq p hp
    rw [isLow_iff h] at hp
    have := hq (r3 h p - nA A) (by have := r3_lt h p; omega)
    rw [show r3 h p - nA A + nA A = r3 h p by omega, bits3_r3 h, bits3_r3 h] at this
    exact decide_eq_decide.mp this

theorem lozero_iff (X : (Fin 3 → A) → Prop) :
    (∀ p, IsLow p → ¬ X p) ↔ num3 X % 2 ^ nA A = 0 := by
  rw [← num3_lo h, ← nz_iff h]
  simp only [NZ, Lo, not_and]

/-! ### Addition -/

omit h in
theorem decide_maj (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    decide (Maj a b c) = maj (decide a) (decide b) (decide c) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [Maj, maj, ha, hb, hc]

omit h in
theorem decide_xor3 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    decide (Xor3 a b c) = xor3 (decide a) (decide b) (decide c) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [Xor3, xor3, ha, hb, hc]

theorem add_sem (X Y S K : (Fin 3 → A) → Prop) (h1 : ∀ p, IsFirst3 p → ¬ K p)
    (h2 : ∀ p q, IsSucc3 p q → (K q ↔ Maj (X p) (Y p) (K p)))
    (h3 : ∀ p, S p ↔ Xor3 (X p) (Y p) (K p)) (h4 : ∀ p, IsLast3 p → ¬ Maj (X p) (Y p) (K p)) :
    num3 S = num3 X + num3 Y := by
  let c : ℕ → Bool := fun i => if i < nA A ^ 3 then bits3 K i else false
  simp only [num3]
  refine add_check (c := c) ?_ (fun i hi => ?_) (fun i hi => ?_) (by simp [c])
  · simp only [c]
    split_ifs with h0
    · rw [bits3_unr3 h _ h0]
      exact decide_eq_false (h1 _ ((isFirst3_iff h _).mpr (r3_unr3 h h0)))
    · rfl
  · simp only [c, hi, if_true]
    rw [bits3_unr3 h _ hi, bits3_unr3 h _ hi, bits3_unr3 h _ hi, ← decide_maj]
    split_ifs with hi1
    · rw [bits3_unr3 h _ hi1]
      exact decide_eq_decide.mpr (h2 _ _ ((isSucc3_iff h _ _).mpr (by rw [r3_unr3 h hi1, r3_unr3 h hi])))
    · symm
      exact decide_eq_false (h4 _ ((isLast3_iff h _).mpr (by rw [r3_unr3 h hi]; omega)))
  · simp only [c, hi, if_true]
    rw [bits3_unr3 h _ hi, bits3_unr3 h _ hi, bits3_unr3 h _ hi, bits3_unr3 h _ hi,
      ← decide_xor3]
    exact decide_eq_decide.mpr (h3 _)

theorem add_exists (X Y : (Fin 3 → A) → Prop) (hb : num3 X + num3 Y < 2 ^ (nA A ^ 3)) :
    let S := fun p => sumBits (bits3 X) (bits3 Y) (r3 h p) = true
    let K := fun p => carry (bits3 X) (bits3 Y) (r3 h p) = true
    (∀ p, IsFirst3 p → ¬ K p) ∧ (∀ p q, IsSucc3 p q → (K q ↔ Maj (X p) (Y p) (K p))) ∧
    (∀ p, S p ↔ Xor3 (X p) (Y p) (K p)) ∧ (∀ p, IsLast3 p → ¬ Maj (X p) (Y p) (K p)) ∧
    num3 S = num3 X + num3 Y := by
  intro S K
  have hK : ∀ p, (K p ↔ carry (bits3 X) (bits3 Y) (r3 h p) = true) := fun p => Iff.rfl
  have hc1 : ∀ p, decide (Maj (X p) (Y p) (K p)) = carry (bits3 X) (bits3 Y) (r3 h p + 1) := by
    intro p
    rw [decide_maj, ← bits3_r3 h, ← bits3_r3 h]
    simp only [carry]
    congr 1
  refine ⟨fun p hp => ?_, fun p q hpq => ?_, fun p => ?_, fun p hp => ?_, ?_⟩
  · have := hK p
    rw [(isFirst3_iff h _).mp hp] at this
    simpa [carry] using this
  · have := hK q
    rw [(isSucc3_iff h _ _).mp hpq] at this
    rw [this, ← hc1 p, decide_eq_true_iff]
  · simp only [S, sumBits]
    have e : xor3 (bits3 X (r3 h p)) (bits3 Y (r3 h p)) (carry (bits3 X) (bits3 Y) (r3 h p)) =
        decide (Xor3 (X p) (Y p) (K p)) := by
      rw [decide_xor3, bits3_r3 h, bits3_r3 h]
      congr 1
    rw [e, decide_eq_true_iff]
  · intro hm
    have := hc1 p
    rw [(isLast3_iff h _).mp hp, carry_n_false hb] at this
    exact absurd (decide_eq_true hm) (by rw [this]; simp)
  · simp only [num3]
    have e := bv_sumBits hb
    rw [← e]
    apply bv_congr
    intro i hi
    simp only [S]
    rw [bits3_unr3 h _ hi, r3_unr3 h hi]
    simp

/-! ### Horner tableaux -/

omit h in
theorem bitsOf_bv {n : ℕ} (x : ℕ → Bool) {i : ℕ} (hi : i < n) : bitsOf (bv n x) i = x i :=
  (bv_eq_iff n _ _).mp (bv_bitsOf (bv_lt n x)) i hi

theorem elN_pos (e : A) (hlt : (pos h e).val < nA A) : elN (pos h e).val hlt = e := by
  simp only [elN]
  rw [show (⟨(pos h e).val, hlt⟩ : Fin (CP A).card) = pos h e from Fin.ext rfl, el_pos]

omit h in
theorem maj_iff (a b : Prop) [Decidable a] [Decidable b] (c : Bool) :
    maj (decide a) (decide b) c = true ↔ Maj a b (c = true) := by
  by_cases ha : a <;> by_cases hb : b <;> cases c <;> simp [Maj, maj, ha, hb]

omit h in
theorem xor3_iff (a b : Prop) [Decidable a] [Decidable b] (c : Bool) :
    xor3 (decide a) (decide b) c = true ↔ Xor3 a b (c = true) := by
  by_cases ha : a <;> by_cases hb : b <;> cases c <;> simp [Xor3, xor3, ha, hb]

theorem prevRow_iff (R : ℕ → ℕ → Bool) (e : A) (p : Fin 3 → A) :
    prevRow (nA A) R (pos h e).val (r3 h p) = true ↔
      ∃ e', IsSucc e e' ∧ ∃ p', IsSucc3 p' p ∧ R (pos h e').val (r3 h p') = true := by
  simp only [prevRow]
  by_cases hK : (pos h e).val + 1 = nA A
  · simp only [hK, if_true, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro e' he'
    rw [isSucc_iff h] at he'
    have := pos_lt h e'
    omega
  · simp only [hK, if_false, dbl]
    by_cases h0 : r3 h p = 0
    · simp only [h0, if_true, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro e' _ p' hp'
      rw [isSucc3_iff h] at hp'
      omega
    · simp only [h0, if_false]
      have hlt : (pos h e).val + 1 < nA A := by have := pos_lt h e; omega
      have hi : r3 h p - 1 < nA A ^ 3 := by have := r3_lt h p; omega
      constructor
      · intro hr
        refine ⟨elN _ hlt, (isSucc_iff h _ _).mpr (pos_elN h hlt), unr3 _ hi,
          (isSucc3_iff h _ _).mpr (by rw [r3_unr3 h hi]; omega), ?_⟩
        rw [pos_elN h hlt, r3_unr3 h hi]; exact hr
      · rintro ⟨e', he', p', hp', hr⟩
        rw [isSucc_iff h] at he'
        rw [isSucc3_iff h] at hp'
        rw [he', show r3 h p' = r3 h p - 1 by omega] at hr
        exact hr

theorem horner_sem (y : A → Prop) (X Z : (Fin 3 → A) → Prop) (T K : A → (Fin 3 → A) → Prop)
    (hH : HornerSem y X Z T K) : num1 h y * num3 X = num3 Z := by
  rcases Nat.eq_zero_or_pos (nA A) with h0 | hN
  · simp [num1, num3, h0, bv]
  set n := nA A ^ 3
  let R : ℕ → ℕ → Bool := fun r i =>
    if hr : r < nA A then (if hi : i < n then decide (T (elN r hr) (unr3 i hi)) else false)
    else false
  let C : ℕ → ℕ → Bool := fun r i =>
    if hr : r < nA A then (if hi : i < n then decide (K (elN r hr) (unr3 i hi)) else false)
    else false
  have hRe : ∀ e p, R (pos h e).val (r3 h p) = decide (T e p) := by
    intro e p
    simp only [R, dif_pos (pos_lt h e), dif_pos (show r3 h p < n from r3_lt h p), elN_pos h,
      unr3_r3 h p]
  have hCe : ∀ e p, C (pos h e).val (r3 h p) = decide (K e p) := by
    intro e p
    simp only [C, dif_pos (pos_lt h e), dif_pos (show r3 h p < n from r3_lt h p), elN_pos h,
      unr3_r3 h p]
  have hprev : ∀ e p, prevRow (nA A) R (pos h e).val (r3 h p) =
      decide (∃ e', IsSucc e e' ∧ ∃ p', IsSucc3 p' p ∧ T e' p') := by
    intro e p
    rw [Bool.eq_iff_iff, prevRow_iff h, decide_eq_true_iff]
    simp only [hRe, decide_eq_true_iff]
  have hadd : ∀ e p, addend (bits1 h y) (bits3 X) (pos h e).val (r3 h p) = decide (y e ∧ X p) := by
    intro e p
    simp only [addend, bits1_pos h, bits3_r3 h]
    by_cases a : y e <;> by_cases b : X p <;> simp [a, b]
  have hOK : HornerOK n (nA A) (bits1 h y) (bits3 X) R C := by
    intro r hr
    set e := elN r hr
    have hre : (pos h e).val = r := pos_elN h hr
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_, ?_, fun hr1 hn => ?_⟩
    · simp only [C, hr, dif_pos]
      split_ifs with hi
      · exact decide_eq_false ((hH e _).1 ((isFirst3_iff h _).mpr (r3_unr3 h hi)))
      · rfl
    · set p := unr3 i hi
      have hp : r3 h p = i := r3_unr3 h hi
      obtain ⟨-, hsucc, -, hlast, -, -⟩ := hH e p
      have e1 := hprev e p
      have e2 := hadd e p
      have e3 := hCe e p
      rw [hre, hp] at e1 e2 e3
      rw [e1, e2, e3, ← decide_maj]
      by_cases hi1 : i + 1 < n
      · have e4 := hCe e (unr3 (i + 1) hi1)
        rw [hre, r3_unr3 h hi1] at e4
        rw [e4]
        exact decide_eq_decide.mpr (hsucc _ ((isSucc3_iff h _ _).mpr (by rw [r3_unr3 h hi1, hp])))
      · simp only [C, hr, dif_pos, show ¬ (i + 1 < n) from hi1, dif_neg, not_false_eq_true]
        symm
        exact decide_eq_false (hlast ((isLast3_iff h _).mpr (by rw [hp]; omega)))
    · set p := unr3 i hi
      have hp : r3 h p = i := r3_unr3 h hi
      obtain ⟨-, -, hxor, -, -, -⟩ := hH e p
      have e1 := hprev e p
      have e2 := hadd e p
      have e3 := hCe e p
      have e4 := hRe e p
      rw [hre, hp] at e1 e2 e3 e4
      rw [e1, e2, e3, e4, ← decide_xor3]
      exact decide_eq_decide.mpr hxor
    · simp [C, hr]
    · have hn1 : n - 1 < n := by omega
      set p := unr3 (n - 1) hn1
      obtain ⟨-, -, -, -, htop, -⟩ := hH e p
      have e4 := hRe (elN (r + 1) hr1) p
      rw [pos_elN h hr1, r3_unr3 h hn1] at e4
      rw [e4]
      exact decide_eq_false (htop ((isLast3_iff h _).mpr (by rw [r3_unr3 h hn1]; omega)) _
        ((isSucc_iff h _ _).mpr (by rw [pos_elN h hr1, hre])))
  have hs := horner_sound hOK 0 hN
  rw [tv_zero] at hs
  simp only [num1, num3]
  rw [← hs]
  apply bv_congr
  intro i hi
  have e4 := hRe (elN 0 hN) (unr3 i hi)
  rw [pos_elN h hN, r3_unr3 h hi] at e4
  rw [e4, bits3_unr3 h _ hi]
  exact decide_eq_decide.mpr ((hH _ _).2.2.2.2.2 ((isFirst_iff h _).mpr (pos_elN h hN)))

theorem horner_exists_sem (y : A → Prop) (X Z : (Fin 3 → A) → Prop)
    (hZ : num3 Z = num1 h y * num3 X) (hb : num1 h y * num3 X < 2 ^ (nA A ^ 3)) :
    ∃ T K : A → (Fin 3 → A) → Prop, HornerSem y X Z T K := by
  set n := nA A ^ 3
  have hb' : bv (nA A) (bits1 h y) * bv n (bits3 X) < 2 ^ n := hb
  have hOK := horner_exists (bits1 h y) (bits3 X) hb'
  set R : ℕ → ℕ → Bool := fun r => bitsOf (tv (nA A) (bits1 h y) r * bv n (bits3 X))
  set C : ℕ → ℕ → Bool := fun r => carry (prevRow (nA A) R r) (addend (bits1 h y) (bits3 X) r)
  refine ⟨fun e p => R (pos h e).val (r3 h p) = true, fun e p => C (pos h e).val (r3 h p) = true,
    fun e p => ?_⟩
  have hr := pos_lt h e
  have hi := r3_lt h p
  obtain ⟨h0, hc, hs, hn, htop⟩ := hOK _ hr
  have hprev := prevRow_iff h R e p
  have hadd : addend (bits1 h y) (bits3 X) (pos h e).val (r3 h p) = decide (y e ∧ X p) := by
    simp only [addend, bits1_pos h, bits3_r3 h]
    by_cases a : y e <;> by_cases b : X p <;> simp [a, b]
  have hdp : decide (∃ e', IsSucc e e' ∧ ∃ p', IsSucc3 p' p ∧ R (pos h e').val (r3 h p') = true) =
      prevRow (nA A) R (pos h e).val (r3 h p) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hprev]
  refine ⟨fun hf => ?_, fun q hq => ?_, ?_, fun hl => ?_, fun hl e' he' => ?_, fun hf => ?_⟩ <;>
    beta_reduce
  · rw [(isFirst3_iff h _).mp hf]; simp only [C] at h0 ⊢; rw [h0]; simp
  · rw [(isSucc3_iff h _ _).mp hq]
    have := hc _ hi
    simp only [C] at this ⊢
    rw [this, ← hdp, hadd, maj_iff]
  · have := hs _ hi
    rw [this, ← hdp, hadd]
    simp only [C]
    rw [xor3_iff]
  · intro hm
    have := hc _ hi
    rw [(isLast3_iff h _).mp hl] at this
    simp only [C] at this hn
    rw [hn, ← hdp, hadd] at this
    exact absurd ((maj_iff _ _ _).mpr hm) (by rw [← this]; simp)
  · rw [isSucc_iff h] at he'
    have := htop (by rw [← he']; exact pos_lt h e') (by omega)
    have hn1 : n - 1 = r3 h p := by have := (isLast3_iff h _).mp hl; omega
    rw [hn1] at this
    rw [he']
    simp [this]
  · rw [(isFirst_iff h _).mp hf]
    simp only [R, tv_zero]
    have e1 : bv (nA A) (bits1 h y) * bv n (bits3 X) = bv n (bits3 Z) := by
      show num1 h y * num3 X = num3 Z
      rw [hZ]
    rw [e1, bitsOf_bv _ hi, bits3_r3 h, decide_eq_true_iff]

end Proof
