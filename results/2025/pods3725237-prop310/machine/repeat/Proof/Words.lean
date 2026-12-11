import Proof.Lin
import Proof.Machine

/-!
# Letter codes, encoded words and factors

Letters are coded by natural numbers: `0` is never used (it is the default value of `getD`),
`1` is `#`, letters of `Letter k St` are `2, …, N + 1`, the bit `b` at position `r` of a counter
is `bitC r b`, and the fresh letters `@ⱼ` come last.

A word is described by a number `B` of blocks, the bits `β b r` of the counter of each block and
the letter `λ b` of each block (`encW`).
-/

namespace Proof

open Classical

section Codes

variable (k : ℕ) (St : Type) [Fintype St] [DecidableEq St]

/-- Number of letters. -/
noncomputable def nL : ℕ := Fintype.card (Letter k St)

/-- The code of `#`. -/
def hashC : ℕ := 1

/-- The code of a letter. -/
noncomputable def code (l : Letter k St) : ℕ := 2 + (Fintype.equivFin (Letter k St) l).val

/-- The code of bit `b` at position `r`. -/
noncomputable def bitC (r : ℕ) (b : Bool) : ℕ := 2 + nL k St + 2 * r + (if b then 1 else 0)

/-- The code of `@ⱼ`. -/
noncomputable def atC (m j : ℕ) : ℕ := 2 + nL k St + 2 * m + j

variable {k St}

lemma code_lt (l : Letter k St) : code k St l < 2 + nL k St := by
  have := (Fintype.equivFin (Letter k St) l).isLt
  simp only [code, nL]; omega

lemma two_le_code (l : Letter k St) : 2 ≤ code k St l := by simp [code]

lemma code_inj {l l' : Letter k St} (h : code k St l = code k St l') : l = l' := by
  simp only [code] at h
  exact (Fintype.equivFin (Letter k St)).injective (Fin.ext (by omega))

lemma bitC_inj {r r' : ℕ} {b b' : Bool} (h : bitC k St r b = bitC k St r' b') : r = r' ∧ b = b' := by
  simp only [bitC] at h
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at h
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · exact ⟨by omega, rfl⟩

lemma code_ne_bitC (l : Letter k St) (r : ℕ) (b : Bool) : code k St l ≠ bitC k St r b := by
  have := code_lt l; simp only [bitC]; split_ifs <;> omega

lemma hashC_ne_code (l : Letter k St) : hashC ≠ code k St l := by
  have := two_le_code l; simp only [hashC]; omega

lemma hashC_ne_bitC (r : ℕ) (b : Bool) : hashC ≠ bitC k St r b := by
  simp only [hashC, bitC]; omega

lemma atC_ne_code (m j : ℕ) (l : Letter k St) : atC k St m j ≠ code k St l := by
  have := code_lt l; simp only [atC]; omega

lemma atC_ne_bitC {m r : ℕ} (hr : r < m) (j : ℕ) (b : Bool) : atC k St m j ≠ bitC k St r b := by
  simp only [atC, bitC]; split_ifs <;> omega

lemma atC_inj {m j j' : ℕ} (h : atC k St m j = atC k St m j') : j = j' := by
  simp only [atC] at h; omega

/-- The codes of the letters satisfying `P`. -/
noncomputable def lset (P : Letter k St → Prop) : List ℕ :=
  ((Finset.univ : Finset (Letter k St)).filter P).toList.map (code k St)

lemma mem_lset {P : Letter k St → Prop} {c : ℕ} : c ∈ lset P ↔ ∃ l, P l ∧ code k St l = c := by
  simp [lset]

lemma code_mem_lset {P : Letter k St → Prop} {l : Letter k St} : code k St l ∈ lset P ↔ P l := by
  rw [mem_lset]
  constructor
  · rintro ⟨l', h, he⟩; rwa [← code_inj he]
  · intro h; exact ⟨l, h, rfl⟩

lemma bitC_not_mem_lset {P : Letter k St → Prop} (r : ℕ) (b : Bool) : bitC k St r b ∉ lset P := by
  rw [mem_lset]; rintro ⟨l, -, h⟩; exact code_ne_bitC l r b h

lemma hashC_not_mem_lset {P : Letter k St → Prop} : hashC ∉ lset P := by
  rw [mem_lset]; rintro ⟨l, -, h⟩; exact hashC_ne_code l h.symm

lemma atC_not_mem_lset {P : Letter k St → Prop} (m j : ℕ) : atC k St m j ∉ lset P := by
  rw [mem_lset]; rintro ⟨l, -, h⟩; exact atC_ne_code m j l h.symm

lemma zero_not_mem_lset {P : Letter k St → Prop} : 0 ∉ lset P := by
  rw [mem_lset]; rintro ⟨l, -, h⟩; have := two_le_code l; omega

/-- The two bits at position `r`. -/
noncomputable def bitAt (r : ℕ) : List ℕ := [bitC k St r false, bitC k St r true]

/-- All bits at positions below `m`. -/
noncomputable def allBits (m : ℕ) : List ℕ := (List.range m).flatMap (bitAt (k := k) (St := St))

lemma mem_bitAt {r c : ℕ} : c ∈ bitAt (k := k) (St := St) r ↔ ∃ b, c = bitC k St r b := by
  simp only [bitAt, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h) <;> exact ⟨_, h⟩
  · rintro ⟨b, rfl⟩; cases b <;> simp

lemma mem_allBits {m c : ℕ} : c ∈ allBits (k := k) (St := St) m ↔ ∃ r < m, ∃ b, c = bitC k St r b := by
  simp only [allBits, List.mem_flatMap, List.mem_range, mem_bitAt]

end Codes

/-! ## Counters -/

/-- The value of the first `m` bits of `f`. -/
def bval (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => bval f m + (if f m then 2 ^ m else 0)

lemma bval_lt (f : ℕ → Bool) (m : ℕ) : bval f m < 2 ^ m := by
  induction m with
  | zero => simp [bval]
  | succ m ih => simp only [bval, pow_succ]; split_ifs <;> omega

lemma bval_congr {f g : ℕ → Bool} {m : ℕ} (h : ∀ r < m, f r = g r) : bval f m = bval g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [bval]; rw [ih (fun r hr => h r (by omega)), h m (by omega)]

lemma bval_inj {f g : ℕ → Bool} {m : ℕ} (h : bval f m = bval g m) : ∀ r < m, f r = g r := by
  induction m with
  | zero => intro r hr; omega
  | succ m ih =>
    simp only [bval] at h
    have h1 := bval_lt f m
    have h2 := bval_lt g m
    have hm : f m = g m := by
      cases hf : f m <;> cases hg : g m <;> simp [hf, hg] at h ⊢ <;> omega
    have h' : bval f m = bval g m := by rw [hm] at h; omega
    intro r hr
    rcases Nat.lt_or_ge r m with h3 | h3
    · exact ih h' r h3
    · rw [show r = m by omega]; exact hm

lemma bval_testBit (n m : ℕ) : bval (fun r => n.testBit r) m = n % 2 ^ m := by
  induction m with
  | zero => simp [bval, Nat.mod_one]
  | succ m ih =>
    simp only [bval, ih]
    rw [Nat.mod_pow_succ]
    have : n / 2 ^ m % 2 = if n.testBit m then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; split_ifs with h <;> simp_all <;> omega
    rw [this]; split_ifs <;> ring

lemma testBit_bval (f : ℕ → Bool) {m r : ℕ} (hr : r < m) : (bval f m).testBit r = f r := by
  have h := bval_testBit (bval f m) m
  rw [Nat.mod_eq_of_lt (bval_lt f m)] at h
  exact (bval_inj h r hr)

lemma bval_all_true_iff (f : ℕ → Bool) (m : ℕ) : bval f m + 1 = 2 ^ m ↔ ∀ r < m, f r = true := by
  induction m with
  | zero => simp [bval]
  | succ m ih =>
    simp only [bval, pow_succ]
    have := bval_lt f m
    constructor
    · intro h r hr
      cases hfm : f m
      · simp [hfm] at h; omega
      · simp [hfm] at h
        rcases Nat.lt_or_ge r m with h1 | h1
        · exact (ih.mp (by omega)) r h1
        · rw [show r = m by omega]; exact hfm
    · intro h
      have h1 := ih.mpr (fun r hr => h r (by omega))
      rw [h m (by omega)]; simp; omega

/-- The increment of a counter, bit by bit. -/
def incr (f : ℕ → Bool) (j : ℕ) : Bool := xor (f j) (decide (∀ r < j, f r = true))

lemma bval_incr (f : ℕ → Bool) (m : ℕ) : bval (incr f) m = (bval f m + 1) % 2 ^ m := by
  induction m with
  | zero => simp [bval]
  | succ m ih =>
    simp only [bval, ih]
    have hlt := bval_lt f m
    by_cases hc : ∀ r < m, f r = true
    · have h1 := (bval_all_true_iff f m).mpr hc
      have hd : decide (∀ r < m, f r = true) = true := decide_eq_true hc
      have hinc : incr f m = !f m := by simp only [incr, hd]; cases f m <;> rfl
      rw [hinc, h1, Nat.mod_self, pow_succ]
      cases f m
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, zero_add, add_zero]
        rw [h1, Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := m); omega)]
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, zero_add]
        rw [show bval f m + 2 ^ m + 1 = 2 ^ m * 2 by omega, Nat.mod_self]
    · have h1 : bval f m + 1 < 2 ^ m := by
        have := (bval_all_true_iff f m).not.mpr hc; omega
      have hd : decide (∀ r < m, f r = true) = false := decide_eq_false hc
      have hinc : incr f m = f m := by simp only [incr, hd]; cases f m <;> rfl
      rw [hinc, Nat.mod_eq_of_lt h1, pow_succ]
      cases f m
      · simp only [Bool.false_eq_true, if_false, add_zero]
        rw [Nat.mod_eq_of_lt (by omega)]
      · simp only [if_true]
        rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The counter of the next block is the successor of the counter of a block, modulo `2 ^ m`,
iff no bit is wrong. -/
lemma bval_succ_iff (f g : ℕ → Bool) (m : ℕ) :
    bval g m = (bval f m + 1) % 2 ^ m ↔ ∀ j < m, g j = incr f j := by
  rw [← bval_incr]
  exact ⟨fun h => bval_inj h, fun h => bval_congr h⟩

/-! ## Factors -/

lemma infix_iff_slice {f w : List ℕ} :
    f <:+: w ↔ ∃ s, s + f.length ≤ w.length ∧ ∀ q < f.length, f.getD q 0 = w.getD (s + q) 0 := by
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨u.length, by simp, fun q hq => ?_⟩
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ hq]
  · rintro ⟨s, hs, h⟩
    refine ⟨w.take s, w.drop (s + f.length), ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro q h1 h2
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
      rcases Nat.lt_or_ge q s with hq | hq
      · rw [List.append_assoc, List.getD_append _ _ _ _ (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_take, hq]
      rcases Nat.lt_or_ge q (s + f.length) with hq' | hq'
      · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
        have := h (q - s) (by omega)
        simp only [List.length_take, show min s w.length = s by omega]
        rw [this]; congr 1; omega
      · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        simp only [List.length_append, List.length_take, show min s w.length = s by omega]
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; omega

/-- A slice of a word. -/
def slice (w : List ℕ) (s l : ℕ) : List ℕ := (w.drop s).take l

lemma slice_infix (w : List ℕ) (s l : ℕ) : slice w s l <:+: w :=
  ⟨w.take s, w.drop (s + l), by
    simp only [slice]
    rw [List.append_assoc, show w.drop (s + l) = (w.drop s).drop l by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]⟩

lemma slice_length {w : List ℕ} {s l : ℕ} (h : s + l ≤ w.length) : (slice w s l).length = l := by
  simp [slice]; omega

lemma slice_getD (w : List ℕ) (s l q : ℕ) (hq : q < l) :
    (slice w s l).getD q 0 = w.getD (s + q) 0 := by
  simp only [slice, List.getD_eq_getElem?_getD, List.getElem?_take, hq, if_true, List.getElem?_drop]

/-! ## Positional characterization of pattern languages -/

/-- `w` is in the language of the pattern `p`, with cut points `c`: item `i` reads
`w[c i, c (i+1))`, whose last letter is in `S` and the others in `L`. -/
def PosOK (p : List Item) (w : List ℕ) (c : ℕ → ℕ) : Prop :=
  c 0 = 0 ∧ c p.length = w.length ∧ ∀ i < p.length, c i < c (i + 1) ∧
    (∀ q, c i ≤ q → q + 1 < c (i + 1) → w.getD q 0 ∈ (p.getD i ([], [])).1) ∧
    w.getD (c (i + 1) - 1) 0 ∈ (p.getD i ([], [])).2

lemma linLang_iff_pos (p : List Item) (w : List ℕ) : LinLang p w ↔ ∃ c, PosOK p w c := by
  induction p generalizing w with
  | nil =>
    simp only [LinLang, PosOK, List.length_nil, Nat.not_lt_zero, false_imp_iff, imp_true_iff,
      and_true]
    constructor
    · rintro rfl; exact ⟨fun _ => 0, rfl, rfl⟩
    · rintro ⟨c, h0, h1⟩; rw [h0] at h1; exact List.eq_nil_of_length_eq_zero h1.symm
  | cons it p ih =>
    obtain ⟨L, S⟩ := it
    simp only [LinLang]
    constructor
    · rintro ⟨u, a, v, rfl, hu, ha, hv⟩
      obtain ⟨c, h0, h1, h2⟩ := (ih v).mp hv
      refine ⟨fun i => if i = 0 then 0 else c (i - 1) + u.length + 1, by simp, ?_, ?_⟩
      · simp [h1]; omega
      · intro i hi
        rcases i with _ | i
        · refine ⟨by simp, fun q _ hq => ?_, ?_⟩
          · simp only [List.getD_cons_zero]
            simp only [if_true, show (0 + 1 : ℕ) ≠ 0 by omega, if_false, h0] at hq
            rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
            exact hu _ (List.getElem_mem _)
          · simp only [show (0 + 1 : ℕ) ≠ 0 by omega, if_false, Nat.add_sub_cancel, h0,
              List.getD_cons_zero, zero_add, Nat.add_sub_cancel]
            rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]; simpa using ha
        · obtain ⟨h3, h4, h5⟩ := h2 i (by simpa using hi)
          refine ⟨by simp; omega, fun q hq1 hq2 => ?_, ?_⟩
          · simp only [show i + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 0 by omega, if_false,
              Nat.add_sub_cancel] at hq1 hq2
            simp only [List.getD_cons_succ]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            rw [show q - u.length = (q - u.length - 1) + 1 by omega, List.getD_cons_succ]
            exact h4 _ (by omega) (by omega)
          · simp only [show i + 1 + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel,
              List.getD_cons_succ]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            rw [show c (i + 1) + u.length - u.length = (c (i + 1) - 1) + 1 by
              have := h3; omega, List.getD_cons_succ]
            exact h5
    · rintro ⟨c, h0, h1, h2⟩
      have hmono : ∀ i ≤ p.length + 1, ∀ i' ≤ i, c i' ≤ c i := by
        intro i hi i' hi'
        induction i with
        | zero => rw [show i' = 0 by omega]
        | succ i ihi =>
          rcases Nat.eq_or_lt_of_le hi' with h | h
          · rw [h]
          · have := (h2 i (by simp; omega)).1
            have := ihi (by omega) (by omega); omega
      have hlen : c 1 ≤ w.length := by
        have := hmono (p.length + 1) le_rfl 1 (by omega); simp at h1; omega
      obtain ⟨h3, h4, h5⟩ := h2 0 (by simp)
      simp only [List.getD_cons_zero, h0, zero_add] at h3 h4 h5
      have hw : w = w.take (c 1 - 1) ++ w.getD (c 1 - 1) 0 :: w.drop (c 1) := by
        conv_lhs => rw [← List.take_append_drop (c 1 - 1) w]
        congr 1
        rw [show c 1 = (c 1 - 1) + 1 by omega, ← List.drop_drop, List.getD_eq_getElem _ _ (by omega)]
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      refine ⟨w.take (c 1 - 1), w.getD (c 1 - 1) 0, w.drop (c 1), hw, ?_, h5, ?_⟩
      · intro y hy
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
        simp only [List.length_take] at hq
        have := h4 q (Nat.zero_le _) (by omega)
        rw [List.getD_eq_getElem _ _ (by omega)] at this
        simpa using this
      · refine (ih _).mpr ⟨fun i => c (i + 1) - c 1, by simp, ?_, fun i hi => ?_⟩
        · simp only [List.length_cons] at h1; simp [h1]
        · obtain ⟨h6, h7, h8⟩ := h2 (i + 1) (by simp; omega)
          have hc1 : c 1 ≤ c (i + 1) := hmono (i + 1) (by omega) 1 (by omega)
          simp only
          refine ⟨by omega, fun q hq1 hq2 => ?_, ?_⟩
          · simp only [List.getD_cons_succ] at h7
            have := h7 (q + c 1) (by omega) (by omega)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at this ⊢
            rwa [Nat.add_comm] at this
          · simp only [List.getD_cons_succ] at h8
            simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h8 ⊢
            rw [show c 1 + (c (i + 1 + 1) - c 1 - 1) = c (i + 1 + 1) - 1 by omega]
            exact h8

end Proof
