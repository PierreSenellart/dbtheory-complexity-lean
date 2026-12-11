import Proof.Succinct.Defs

/-!
# The structure of the words of tables

Unfolding equations for `tailFrom`, and the classification of the suffixes of `wordOf B`.
-/

namespace Proof

namespace Sys

variable (S : Sys)

open Sym

/-! ### Addresses -/

@[simp] theorem length_bitsOf (a : ℕ) : (S.bitsOf a).length = S.m := by simp [bitsOf]

theorem mem_bitsOf {a : ℕ} {x : Sym S.C} :
    x ∈ S.bitsOf a ↔ ∃ j < S.m, x = .bit j (a.testBit j) := by
  simp [bitsOf, eq_comm]

theorem isBit_of_mem_bitsOf {a : ℕ} {x : Sym S.C} (h : x ∈ S.bitsOf a) : IsBit x := by
  obtain ⟨j, -, rfl⟩ := (S.mem_bitsOf).1 h; trivial

theorem bit_mem_bitsOf {a j : ℕ} {b : Bool} (h : (Sym.bit j b : Sym S.C) ∈ S.bitsOf a) :
    j < S.m ∧ a.testBit j = b := by
  obtain ⟨j', hj', h⟩ := (S.mem_bitsOf).1 h
  simp only [Sym.bit.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hj', rfl⟩

theorem getElem_bitsOf {a j : ℕ} (h : j < (S.bitsOf a).length) :
    (S.bitsOf a)[j] = .bit j (a.testBit j) := by
  simp [bitsOf]

theorem bitsOf_drop {a j : ℕ} (h : j < S.m) :
    (S.bitsOf a).drop j = .bit j (a.testBit j) :: (S.bitsOf a).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), getElem_bitsOf]

theorem bitsOf_drop_m (a : ℕ) : (S.bitsOf a).drop S.m = [] := by
  simp

theorem testBit_eq_of_bitsOf_eq {a a' : ℕ} (h : S.bitsOf a = S.bitsOf a') {j : ℕ} (hj : j < S.m) :
    a.testBit j = a'.testBit j := by
  have := congrArg (fun l => l[j]?) h
  simp only [bitsOf, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.some.injEq, Sym.bit.injEq, true_and] at this
  exact this

theorem eq_of_bitsOf_eq {a a' : ℕ} (ha : a < 2 ^ S.m) (ha' : a' < 2 ^ S.m)
    (h : S.bitsOf a = S.bitsOf a') : a = a' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < S.m
  · exact S.testBit_eq_of_bitsOf_eq h hj
  · push Not at hj
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hj)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by norm_num) hj))]

theorem eq_of_testBit_eq_lt {a a' : ℕ} (ha : a < 2 ^ S.m) (ha' : a' < 2 ^ S.m)
    (h : ∀ j < S.m, a.testBit j = a'.testBit j) : a = a' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < S.m
  · exact h j hj
  · push Not at hj
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hj)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by norm_num) hj))]

/-! ### A run of bits followed by another letter -/

theorem bits_prefix {A V R R' : List (Sym S.C)} {x0 z : Sym S.C} (hA : ∀ x ∈ A, IsBit x)
    (hV : ∀ x ∈ V, IsBit x) (hx0 : ¬ IsBit x0) (h : A ++ x0 :: R = V ++ z :: R') :
    (IsBit z → z ∈ A) ∧ (¬ IsBit z → V = A ∧ z = x0 ∧ R' = R) := by
  induction A generalizing V with
  | nil =>
    cases V with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun h => absurd h hx0, fun _ => ⟨rfl, rfl, rfl⟩⟩
    | cons v V =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact absurd (hV _ (by simp)) hx0
  | cons a A ih =>
    cases V with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨fun _ => by simp, fun h' => absurd (hA _ (by simp)) h'⟩
    | cons v V =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2⟩ := ih (fun x hx => hA x (by simp [hx])) (fun x hx => hV x (by simp [hx])) h
      exact ⟨fun hz => by simp [h1 hz], fun hz => by
        obtain ⟨rfl, rfl, rfl⟩ := h2 hz; exact ⟨rfl, rfl, rfl⟩⟩

/-! ### Rows -/

theorem blockFrom_append (cs ds : List S.C) (a : ℕ) :
    S.blockFrom (cs ++ ds) a = S.blockFrom cs a ++ S.blockFrom ds (a + cs.length) := by
  induction cs generalizing a with
  | nil => simp [blockFrom]
  | cons c cs ih =>
    rw [List.cons_append, blockFrom, blockFrom, ih, List.length_cons,
      show a + 1 + cs.length = a + (cs.length + 1) by omega]
    simp

theorem mem_blockFrom {cs : List S.C} {a : ℕ} {x : Sym S.C} (h : x ∈ S.blockFrom cs a) :
    IsBit x ∨ ∃ c ∈ cs, x = .cell c := by
  induction cs generalizing a with
  | nil => simp [blockFrom] at h
  | cons c cs ih =>
    simp only [blockFrom, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact Or.inl (S.isBit_of_mem_bitsOf h)
    · exact Or.inr ⟨c, by simp, rfl⟩
    · rcases ih h with h | ⟨c', hc', rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', by simp [hc'], rfl⟩

theorem sep_notMem_blockFrom {cs : List S.C} {a : ℕ} : (Sym.sep : Sym S.C) ∉ S.blockFrom cs a := by
  intro h; rcases S.mem_blockFrom h with h | ⟨_, _, h⟩ <;> cases h

theorem stop_notMem_blockFrom {cs : List S.C} {a : ℕ} :
    (Sym.stop : Sym S.C) ∉ S.blockFrom cs a := by
  intro h; rcases S.mem_blockFrom h with h | ⟨_, _, h⟩ <;> cases h

theorem start_notMem_blockFrom {cs : List S.C} {a : ℕ} :
    (Sym.start : Sym S.C) ∉ S.blockFrom cs a := by
  intro h; rcases S.mem_blockFrom h with h | ⟨_, _, h⟩ <;> cases h

theorem dollar_notMem_blockFrom {cs : List S.C} {a j : ℕ} :
    (Sym.dollar j : Sym S.C) ∉ S.blockFrom cs a := by
  intro h; rcases S.mem_blockFrom h with h | ⟨_, _, h⟩ <;> cases h

theorem mem_after {bs : List (List S.C)} {x : Sym S.C} (h : x ∈ S.after bs) :
    x = .stop ∨ x = .sep ∨ IsBit x ∨ ∃ b ∈ bs, ∃ c ∈ b, x = .cell c := by
  induction bs with
  | nil => simp [after] at h; exact Or.inl h
  | cons b bs ih =>
    simp only [after, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact Or.inr (Or.inl rfl)
    · rcases S.mem_blockFrom h with h | ⟨c, hc, rfl⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨b, by simp, c, hc, rfl⟩))
    · rcases ih h with h | h | h | ⟨b', hb', c, hc, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨b', by simp [hb'], c, hc, rfl⟩))

theorem count_sep_blockFrom (cs : List S.C) (a : ℕ) : (S.blockFrom cs a).count .sep = 0 :=
  List.count_eq_zero.2 S.sep_notMem_blockFrom

theorem count_sep_after (bs : List (List S.C)) : (S.after bs).count .sep = bs.length := by
  induction bs with
  | nil => simp [after]
  | cons b bs ih =>
    simp only [after, List.count_cons_self, List.count_append, count_sep_blockFrom, ih,
      List.length_cons]
    omega

/-! ### Unfolding `tailFrom` -/

theorem cellAt_eq_some {B : List (List S.C)} {t a : ℕ} {c : S.C} :
    S.cellAt B t a = some c ↔ ∃ ht : t < B.length, ∃ ha : a < (B[t]'ht).length, (B[t]'ht)[a] = c := by
  unfold cellAt
  constructor
  · intro h
    rcases hB : B[t]? with _ | b
    · simp [hB] at h
    · rw [hB] at h
      simp only [Option.bind_some] at h
      have ht : t < B.length := by
        by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at hB
      have hb : B[t] = b := by simpa [List.getElem?_eq_getElem ht] using hB
      subst hb
      have ha : a < (B[t]).length := by
        by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at h
      exact ⟨ht, ha, by simpa [List.getElem?_eq_getElem ha] using h⟩
  · rintro ⟨ht, ha, rfl⟩
    simp [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ha]

theorem getD_eq_getElem' {B : List (List S.C)} {t : ℕ} (ht : t < B.length) :
    B.getD t [] = B[t]'ht := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

theorem tailFrom_of_lt {B : List (List S.C)} {t a : ℕ} {c : S.C} (h : S.cellAt B t a = some c) :
    S.tailFrom B t a = S.bitsOf a ++ .cell c :: S.tailFrom B t (a + 1) := by
  obtain ⟨ht, ha, rfl⟩ := (S.cellAt_eq_some).1 h
  unfold tailFrom
  rw [S.getD_eq_getElem' ht, List.drop_eq_getElem_cons ha]
  simp [blockFrom]

theorem tailFrom_of_ge {B : List (List S.C)} {t a : ℕ} (h : (B.getD t []).length ≤ a) :
    S.tailFrom B t a = S.after (B.drop (t + 1)) := by
  unfold tailFrom
  rw [List.drop_eq_nil_of_le h]
  simp [blockFrom]

theorem after_drop_of_lt {B : List (List S.C)} {t : ℕ} (h : t < B.length) :
    S.after (B.drop t) = .sep :: S.tailFrom B t 0 := by
  rw [List.drop_eq_getElem_cons h]
  simp [after, tailFrom, List.getElem?_eq_getElem h]

theorem after_drop_of_ge {B : List (List S.C)} {t : ℕ} (h : B.length ≤ t) :
    S.after (B.drop t) = [.stop] := by
  rw [List.drop_eq_nil_of_le h]; rfl

theorem cellAt_none_of_ge {B : List (List S.C)} {t a : ℕ} (h : (B.getD t []).length ≤ a) :
    S.cellAt B t a = none := by
  unfold cellAt
  rcases hB : B[t]? with _ | b
  · rfl
  · simp only [Option.bind_some]
    have ht : t < B.length := by
      by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at hB
    have hb : B[t] = b := by simpa [List.getElem?_eq_getElem ht] using hB
    rw [S.getD_eq_getElem' ht, hb] at h
    exact List.getElem?_eq_none h

theorem cellAt_isSome {B : List (List S.C)} {t a : ℕ} (ha : a < (B.getD t []).length) :
    ∃ c, S.cellAt B t a = some c := by
  have ht : t < B.length := by
    by_contra hc; push Not at hc; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc] at ha
  rw [S.getD_eq_getElem' ht] at ha
  exact ⟨_, (S.cellAt_eq_some).2 ⟨ht, ha, rfl⟩⟩

/-! ### Suffixes -/

theorem suffix_append_cases {α : Type} {s l1 l2 : List α} (h : s <:+ l1 ++ l2) :
    s <:+ l2 ∨ ∃ k < l1.length, s = l1.drop k ++ l2 := by
  obtain ⟨p, hp⟩ := h
  rcases List.append_eq_append_iff.1 hp with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · rcases as with _ | ⟨x, as⟩
    · left; simp only [List.append_nil] at h1; subst h1; simp only [List.nil_append] at h2
      exact h2 ▸ List.suffix_refl _
    · right
      refine ⟨p.length, ?_, ?_⟩
      · rw [h1]; simp only [List.length_append, List.length_cons]; omega
      · rw [h2, h1]; simp
  · left; exact ⟨bs, h2.symm⟩

theorem suffix_tailFrom {B : List (List S.C)} :
    ∀ n t a, B.length - t ≤ n → ∀ s, s <:+ S.tailFrom B t a →
      s = [] ∨ s = [.stop] ∨ (∃ t', t < t' ∧ t' < B.length ∧ s = .sep :: S.tailFrom B t' 0) ∨
      ∃ t' i c k, S.cellAt B t' i = some c ∧ k ≤ S.m ∧
        s = (S.bitsOf i).drop k ++ .cell c :: S.tailFrom B t' (i + 1) := by
  intro n
  induction n with
  | zero =>
    intro t a hn s hs
    have hB : B.length ≤ t := by omega
    have : (B.getD t []).length ≤ a := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hB]
    rw [S.tailFrom_of_ge this, S.after_drop_of_ge (by omega)] at hs
    rcases List.suffix_cons_iff.1 hs with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (List.eq_nil_of_suffix_nil h)
  | succ n ih =>
    intro t a hn s hs
    -- first the cells of row `t`
    obtain ⟨k0, hk0⟩ : ∃ k0, (B.getD t []).length - a = k0 := ⟨_, rfl⟩
    induction k0 generalizing a with
    | zero =>
      rw [S.tailFrom_of_ge (by omega)] at hs
      by_cases ht : t + 1 < B.length
      · rw [S.after_drop_of_lt ht] at hs
        rcases List.suffix_cons_iff.1 hs with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨t + 1, by omega, ht, h⟩))
        · rcases ih (t + 1) 0 (by omega) s h with h | h | ⟨t', ht', ht'', h⟩ | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl ⟨t', by omega, ht'', h⟩))
          · exact Or.inr (Or.inr (Or.inr h))
      · rw [S.after_drop_of_ge (by omega)] at hs
        rcases List.suffix_cons_iff.1 hs with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (List.eq_nil_of_suffix_nil h)
    | succ k0 ihk =>
      obtain ⟨c, hc⟩ := S.cellAt_isSome (B := B) (t := t) (a := a) (by omega)
      rw [S.tailFrom_of_lt hc, show S.bitsOf a ++ .cell c :: S.tailFrom B t (a + 1) =
        (S.bitsOf a ++ [.cell c]) ++ S.tailFrom B t (a + 1) by simp] at hs
      rcases suffix_append_cases hs with h | ⟨k, hk, h⟩
      · exact ihk (a + 1) h (by omega)
      · simp only [List.length_append, length_bitsOf, List.length_singleton] at hk
        rw [List.drop_append_of_le_length (by simp; omega)] at h
        exact Or.inr (Or.inr (Or.inr ⟨t, a, c, k, hc, by omega, by simpa using h⟩))

/-- The classification of the suffixes of the word of a table. -/
theorem suffix_wordOf {B : List (List S.C)} {s : List (Sym S.C)} (hs : s <:+ S.wordOf B) :
    s = S.wordOf B ∨ s = [] ∨ s = [.stop] ∨
      (∃ t', 0 < t' ∧ t' < B.length ∧ s = .sep :: S.tailFrom B t' 0) ∨
      ∃ t' i c k, S.cellAt B t' i = some c ∧ k ≤ S.m ∧
        s = (S.bitsOf i).drop k ++ .cell c :: S.tailFrom B t' (i + 1) := by
  rcases List.suffix_cons_iff.1 hs with h | h
  · exact Or.inl h
  · exact Or.inr (S.suffix_tailFrom B.length 0 0 (by omega) s h)

theorem suffix_wordOf_cell {B : List (List S.C)} {c : S.C} {s : List (Sym S.C)}
    (hs : .cell c :: s <:+ S.wordOf B) :
    ∃ t i, S.cellAt B t i = some c ∧ s = S.tailFrom B t (i + 1) := by
  rcases S.suffix_wordOf hs with h | h | h | ⟨t, -, -, h⟩ | ⟨t, i, c', k, hc, hk, h⟩
  · rw [wordOf] at h; cases h
  · simp at h
  · simp at h
  · simp at h
  · rcases Nat.lt_or_ge k S.m with hk' | hk'
    · rw [S.bitsOf_drop hk'] at h; simp at h
    · have : k = S.m := le_antisymm hk hk'
      subst this
      simp only [bitsOf_drop_m, List.nil_append, List.cons.injEq, Sym.cell.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, i, hc, rfl⟩

theorem suffix_wordOf_bit {B : List (List S.C)} {j : ℕ} {b : Bool} {s : List (Sym S.C)}
    (hs : .bit j b :: s <:+ S.wordOf B) :
    ∃ t i c, S.cellAt B t i = some c ∧ j < S.m ∧ i.testBit j = b ∧
      Sym.bit j b :: s = (S.bitsOf i).drop j ++ .cell c :: S.tailFrom B t (i + 1) := by
  rcases S.suffix_wordOf hs with h | h | h | ⟨t, -, -, h⟩ | ⟨t, i, c', k, hc, hk, h⟩
  · rw [wordOf] at h; cases h
  · simp at h
  · simp at h
  · simp at h
  · rcases Nat.lt_or_ge k S.m with hk' | hk'
    · have h' := h
      rw [S.bitsOf_drop hk'] at h'
      simp only [List.cons_append, List.cons.injEq, Sym.bit.injEq] at h'
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h'
      exact ⟨t, i, c', hc, hk', rfl, h⟩
    · have : k = S.m := le_antisymm hk hk'
      subst this
      simp [S.bitsOf_drop_m] at h

theorem suffix_wordOf_sep {B : List (List S.C)} {s : List (Sym S.C)}
    (hs : .sep :: s <:+ S.wordOf B) :
    ∃ t, 0 < t ∧ t < B.length ∧ s = S.tailFrom B t 0 := by
  rcases S.suffix_wordOf hs with h | h | h | ⟨t, h0, ht, h⟩ | ⟨t, i, c', k, hc, hk, h⟩
  · rw [wordOf] at h; cases h
  · simp at h
  · simp at h
  · simp only [List.cons.injEq, true_and] at h; exact ⟨t, h0, ht, h⟩
  · rcases Nat.lt_or_ge k S.m with hk' | hk'
    · rw [S.bitsOf_drop hk'] at h; simp at h
    · have : k = S.m := le_antisymm hk hk'
      subst this
      simp [S.bitsOf_drop_m] at h

theorem suffix_wordOf_stop {B : List (List S.C)} {s : List (Sym S.C)}
    (hs : .stop :: s <:+ S.wordOf B) : s = [] := by
  rcases S.suffix_wordOf hs with h | h | h | ⟨t, h0, ht, h⟩ | ⟨t, i, c', k, hc, hk, h⟩
  · rw [wordOf] at h; cases h
  · simp at h
  · simp only [List.cons.injEq, true_and] at h; exact h
  · simp at h
  · rcases Nat.lt_or_ge k S.m with hk' | hk'
    · rw [S.bitsOf_drop hk'] at h; simp at h
    · have : k = S.m := le_antisymm hk hk'
      subst this
      simp [S.bitsOf_drop_m] at h

theorem suffix_wordOf_start {B : List (List S.C)} {s : List (Sym S.C)}
    (hs : .start :: s <:+ S.wordOf B) : s = S.tailFrom B 0 0 := by
  rcases S.suffix_wordOf hs with h | h | h | ⟨t, h0, ht, h⟩ | ⟨t, i, c', k, hc, hk, h⟩
  · simp only [wordOf, List.cons.injEq, true_and] at h; exact h
  · simp at h
  · simp at h
  · simp at h
  · rcases Nat.lt_or_ge k S.m with hk' | hk'
    · rw [S.bitsOf_drop hk'] at h; simp at h
    · have : k = S.m := le_antisymm hk hk'
      subst this
      simp [S.bitsOf_drop_m] at h

theorem dollar_notMem_wordOf {B : List (List S.C)} {j : ℕ} :
    (Sym.dollar j : Sym S.C) ∉ S.wordOf B := by
  intro h
  simp only [wordOf, List.mem_cons, tailFrom, List.mem_append] at h
  rcases h with h | h | h
  · cases h
  · exact S.dollar_notMem_blockFrom h
  · rcases S.mem_after h with h | h | h | ⟨_, _, _, _, h⟩ <;> cases h

/-- A suffix of a suffix. -/
theorem tailFrom_succ_suffix (B : List (List S.C)) (t a : ℕ) :
    S.tailFrom B t (a + 1) <:+ S.tailFrom B t a := by
  by_cases h : a < (B.getD t []).length
  · obtain ⟨c, hc⟩ := S.cellAt_isSome h
    rw [S.tailFrom_of_lt hc]
    exact List.suffix_append_of_suffix (List.suffix_cons _ _)
  · push Not at h
    rw [S.tailFrom_of_ge h, S.tailFrom_of_ge (by omega)]

theorem tailFrom_suffix_zero (B : List (List S.C)) (t a : ℕ) :
    S.tailFrom B t a <:+ S.tailFrom B t 0 := by
  induction a with
  | zero => exact List.suffix_refl _
  | succ a ih => exact (S.tailFrom_succ_suffix B t a).trans ih

theorem tailFrom_next_suffix (B : List (List S.C)) (t a : ℕ) :
    S.tailFrom B (t + 1) 0 <:+ S.tailFrom B t a := by
  unfold tailFrom
  apply List.suffix_append_of_suffix
  by_cases ht : t + 1 < B.length
  · rw [S.after_drop_of_lt ht]
    exact List.suffix_cons _ _
  · rw [S.after_drop_of_ge (show B.length ≤ t + 1 + 1 by omega),
      S.after_drop_of_ge (show B.length ≤ t + 1 by omega)]
    have : B.getD (t + 1) [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show B.length ≤ t + 1 by omega)]
    rw [this]
    exact List.suffix_refl _

theorem tailFrom_suffix_wordOf (B : List (List S.C)) (t a : ℕ) :
    S.tailFrom B t a <:+ S.wordOf B := by
  have : ∀ t, S.tailFrom B t 0 <:+ S.tailFrom B 0 0 := by
    intro t
    induction t with
    | zero => exact List.suffix_refl _
    | succ t ih => exact (S.tailFrom_next_suffix B t 0).trans ih
  exact ((S.tailFrom_suffix_zero B t a).trans (this t)).trans (List.suffix_cons _ _)

end Sys

end Proof
