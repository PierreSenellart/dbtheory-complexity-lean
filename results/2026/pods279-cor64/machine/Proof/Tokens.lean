import Mathlib

/-!
# Token words

An instance is turned into a word of tokens: the binary digits of each number occurrence, then an
end-of-number token carrying a tag (relation and column, or candidate column), and flags.
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PGQ

theorem nat_bits_eq_nil_iff {x : ℕ} : x.bits = [] ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have e := Nat.bit_bodd_div2 x
    have := Nat.bits_append_bit x.div2 x.bodd (fun h0 => by
      by_contra hb
      simp only [Bool.not_eq_true] at hb
      rw [h0, hb] at e
      exact hx (by simpa using e.symm))
    rw [e] at this
    rw [this] at h; cases h
  · rintro rfl; exact Nat.zero_bits

theorem nat_bits_injective : Function.Injective Nat.bits := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [Nat.zero_bits] at h
      exact (nat_bits_eq_nil_iff.mp h.symm).symm
    · have hy : y ≠ 0 := by
        rintro rfl; rw [Nat.zero_bits] at h
        exact absurd (nat_bits_eq_nil_iff.mp h) (by omega)
      have h1 : x.bodd = y.bodd := by rw [Nat.bodd_eq_bits_head, h, ← Nat.bodd_eq_bits_head]
      have h2 : x.div2.bits = y.div2.bits := by rw [Nat.div2_bits_eq_tail, h, Nat.div2_bits_eq_tail]
      have h3 := ih x.div2 (by rw [Nat.div2_val]; omega) h2
      rw [← Nat.bit_bodd_div2 x, ← Nat.bit_bodd_div2 y, h1, h3]

/-! ### Positions in a concatenation of blocks -/

section Flatten

variable {α : Type*}

/-- The start position of block `m`. -/
def st (L : List (List α)) (m : ℕ) : ℕ := ((L.take m).map List.length).sum

theorem st_zero (L : List (List α)) : st L 0 = 0 := by simp [st]

theorem st_cons_succ (a : List α) (L : List (List α)) (m : ℕ) :
    st (a :: L) (m + 1) = a.length + st L m := by simp [st]

theorem st_succ (L : List (List α)) (m : ℕ) (hm : m < L.length) :
    st L (m + 1) = st L m + L[m].length := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a L ih =>
    cases m with
    | zero => simp [st]
    | succ m =>
      rw [st_cons_succ, st_cons_succ, ih m (by simpa using hm)]
      simp [Nat.add_assoc]

theorem st_le_length (L : List (List α)) (m : ℕ) : st L m ≤ L.flatten.length := by
  induction L generalizing m with
  | nil => simp [st]
  | cons a L ih =>
    cases m with
    | zero => simp [st]
    | succ m => rw [st_cons_succ]; simp only [List.flatten_cons, List.length_append]; have := ih m; omega

theorem getElem?_flatten_st (L : List (List α)) (m o : ℕ) (hm : m < L.length)
    (ho : o < L[m].length) : L.flatten[st L m + o]? = some L[m][o] := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a L ih =>
    cases m with
    | zero =>
      simp only [st_zero, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simpa using ho)]
      simp
    | succ m =>
      simp only [List.getElem_cons_succ] at ho ⊢
      rw [st_cons_succ, List.flatten_cons, Nat.add_assoc,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih m (by simpa using hm) ho

theorem exists_st_of_lt (L : List (List α)) (p : ℕ) (hp : p < L.flatten.length) :
    ∃ m o, ∃ hm : m < L.length, o < L[m].length ∧ p = st L m + o := by
  induction L generalizing p with
  | nil => simp at hp
  | cons a L ih =>
    by_cases h : p < a.length
    · exact ⟨0, p, by simp, by simpa using h, by simp [st_zero]⟩
    · have hp' : p - a.length < L.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hp; omega
      obtain ⟨m, o, hm, ho, he⟩ := ih _ hp'
      exact ⟨m + 1, o, by simpa using hm, by simpa using ho, by rw [st_cons_succ]; omega⟩

theorem st_lt_st (L : List (List α)) {m m' : ℕ} (h : m < m') (hm : m < L.length) (o : ℕ)
    (ho : o < L[m].length) : st L m + o < st L m' := by
  induction L generalizing m m' with
  | nil => simp at hm
  | cons a L ih =>
    obtain ⟨m', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
    cases m with
    | zero => rw [st_zero, st_cons_succ]; simp at ho; omega
    | succ m =>
      rw [st_cons_succ, st_cons_succ]
      have := ih (m := m) (m' := m') (by omega) (by simpa using hm) (by simpa using ho)
      omega

theorem st_unique (L : List (List α)) {m m' o o' : ℕ} (hm : m < L.length) (hm' : m' < L.length)
    (ho : o < L[m].length) (ho' : o' < L[m'].length) (h : st L m + o = st L m' + o') :
    m = m' ∧ o = o' := by
  rcases lt_trichotomy m m' with hlt | rfl | hgt
  · have := st_lt_st L hlt hm o ho; omega
  · exact ⟨rfl, by omega⟩
  · have := st_lt_st L hgt hm' o' ho'; omega

end Flatten

/-! ### Tokens -/

/-- The tag of an end-of-number token: a database occurrence (relation, column), a candidate
occurrence (column), or `other` beyond the bound. -/
inductive Tag (K : ℕ) where
  | db (r j : Fin K)
  | cand (j : Fin K)
  | other
  deriving DecidableEq, Fintype

/-- The tokens. -/
inductive Tok (K : ℕ) where
  | bit (b : Bool)
  | ne (t : Tag K)
  | okdb (b : Bool)
  | okc (b : Bool)
  deriving DecidableEq, Fintype

variable {K : ℕ}

/-- Items of a token word: a number occurrence with its tag, or a flag token. -/
inductive Item (K : ℕ) where
  | num (tg : Tag K) (x : ℕ)
  | flag (t : Tok K)

/-- The tokens of an item. -/
def Item.block : Item K → List (Tok K)
  | .num tg x => x.bits.map Tok.bit ++ [Tok.ne tg]
  | .flag t => [t]

/-- Flags are not bits or ends of numbers. -/
def Item.WF : Item K → Prop
  | .num _ _ => True
  | .flag t => (∀ c, t ≠ .bit c) ∧ ∀ tg, t ≠ .ne tg

/-- The token word of a list of items. -/
def word (items : List (Item K)) : List (Tok K) := (items.map Item.block).flatten

/-- The start of item `m`. -/
def stI (items : List (Item K)) (m : ℕ) : ℕ := st (items.map Item.block) m

section Word

variable {items : List (Item K)}

theorem block_length_pos (it : Item K) : 0 < it.block.length := by
  cases it <;> simp [Item.block]

theorem block_ne_iff (it : Item K) (hwf : it.WF) (o : ℕ) (ho : o < it.block.length)
    (tg : Tag K) : it.block[o] = .ne tg ↔ ∃ x, it = .num tg x ∧ o = x.bits.length := by
  cases it with
  | num tg' x =>
    simp only [Item.block, List.length_append, List.length_map, List.length_singleton] at ho
    by_cases hlt : o < x.bits.length
    · simp only [Item.block]
      rw [List.getElem_append_left (by simpa using hlt)]
      simp only [List.getElem_map, reduceCtorEq, false_iff, not_exists, not_and]
      intro x' h1 h2
      simp only [Item.num.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      omega
    · have : o = x.bits.length := by omega
      subst this
      simp only [Item.block]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, Nat.sub_self, List.getElem_singleton, Tok.ne.injEq,
        Item.num.injEq]
      constructor
      · rintro rfl; exact ⟨x, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨x', ⟨rfl, rfl⟩, -⟩; rfl
  | flag t =>
    simp only [Item.block, List.getElem_singleton, reduceCtorEq, false_and, exists_false,
      iff_false]
    exact hwf.2 tg

theorem block_bit_iff (it : Item K) (hwf : it.WF) (o : ℕ) (ho : o < it.block.length)
    (c : Bool) : it.block[o] = .bit c ↔
      ∃ tg x, it = .num tg x ∧ ∃ ho : o < x.bits.length, x.bits[o] = c := by
  cases it with
  | num tg' x =>
    simp only [Item.block, List.length_append, List.length_map, List.length_singleton] at ho
    by_cases hlt : o < x.bits.length
    · simp only [Item.block]
      rw [List.getElem_append_left (by simpa using hlt)]
      simp only [List.getElem_map, Tok.bit.injEq, Item.num.injEq]
      constructor
      · intro h; exact ⟨tg', x, ⟨rfl, rfl⟩, hlt, h⟩
      · rintro ⟨_, _, ⟨rfl, rfl⟩, _, h⟩; exact h
    · have : o = x.bits.length := by omega
      subst this
      simp only [Item.block]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, Nat.sub_self, List.getElem_singleton, reduceCtorEq, false_iff,
        not_exists, not_and, Item.num.injEq]
      rintro _ _ ⟨rfl, rfl⟩ h; omega
  | flag t =>
    simp only [Item.block, List.getElem_singleton, reduceCtorEq, false_and, exists_false,
      iff_false]
    exact hwf.1 c

/-- The tokens of `word items` are described by the items. -/
theorem word_getElem? (p : ℕ) (hp : p < (word items).length) :
    ∃ m o, ∃ hm : m < items.length, ∃ ho : o < items[m].block.length, p = stI items m + o ∧
      (word items)[p]? = some (items[m].block[o]) := by
  obtain ⟨m, o, hm, ho, rfl⟩ := exists_st_of_lt _ p hp
  simp only [List.length_map] at hm
  simp only [List.getElem_map] at ho
  refine ⟨m, o, hm, ho, rfl, ?_⟩
  rw [word, getElem?_flatten_st _ m o (by simpa using hm) (by simpa using ho)]
  simp

theorem word_getElem?_st (m o : ℕ) (hm : m < items.length) (ho : o < items[m].block.length) :
    (word items)[stI items m + o]? = some (items[m].block[o]) := by
  rw [word, stI, getElem?_flatten_st _ m o (by simpa using hm) (by simpa using ho)]
  simp

theorem stI_succ (m : ℕ) (hm : m < items.length) :
    stI items (m + 1) = stI items m + items[m].block.length := by
  rw [stI, st_succ _ _ (by simpa using hm)]; simp [stI]

/-- The position of the end-of-number token of item `m`. -/
def endP (items : List (Item K)) (m : ℕ) (x : ℕ) : ℕ := stI items m + x.bits.length

theorem word_ne_iff (hwf : ∀ it ∈ items, it.WF) (p : ℕ) (tg : Tag K) :
    (word items)[p]? = some (.ne tg) ↔
      ∃ m x, items[m]? = some (.num tg x) ∧ p = endP items m x := by
  constructor
  · intro h
    have hp : p < (word items).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
    obtain ⟨m, o, hm, ho, rfl, he⟩ := word_getElem? p hp
    rw [h, Option.some.injEq, eq_comm, block_ne_iff _ (hwf _ (List.getElem_mem hm)) o ho] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact ⟨m, x, by rw [List.getElem?_eq_getElem hm, hx], rfl⟩
  · rintro ⟨m, x, hm, rfl⟩
    have hm' : m < items.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
    rw [List.getElem?_eq_getElem hm', Option.some.injEq] at hm
    have ho : x.bits.length < items[m].block.length := by rw [hm]; simp [Item.block]
    rw [endP, word_getElem?_st m _ hm' ho, Option.some.injEq,
      block_ne_iff _ (hwf _ (List.getElem_mem hm')) _ ho]
    exact ⟨x, hm, rfl⟩

theorem word_bit_iff (hwf : ∀ it ∈ items, it.WF) (p : ℕ) (c : Bool) :
    (word items)[p]? = some (.bit c) ↔
      ∃ m tg x o, items[m]? = some (.num tg x) ∧ ∃ ho : o < x.bits.length,
        p = stI items m + o ∧ x.bits[o] = c := by
  constructor
  · intro h
    have hp : p < (word items).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
    obtain ⟨m, o, hm, ho, rfl, he⟩ := word_getElem? p hp
    rw [h, Option.some.injEq, eq_comm, block_bit_iff _ (hwf _ (List.getElem_mem hm)) o ho] at he
    obtain ⟨tg, x, hx, ho', hc⟩ := he
    exact ⟨m, tg, x, o, by rw [List.getElem?_eq_getElem hm, hx], ho', rfl, hc⟩
  · rintro ⟨m, tg, x, o, hm, ho, rfl, rfl⟩
    have hm' : m < items.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hm; cases hm
    rw [List.getElem?_eq_getElem hm', Option.some.injEq] at hm
    have ho' : o < items[m].block.length := by rw [hm]; simp [Item.block]; omega
    rw [word_getElem?_st m _ hm' ho', Option.some.injEq,
      block_bit_iff _ (hwf _ (List.getElem_mem hm')) _ ho']
    exact ⟨tg, x, hm, ho, rfl⟩

/-- No bit token precedes the start of an item. -/
theorem not_bit_before_stI (hwf : ∀ it ∈ items, it.WF) (m : ℕ) (hm : m < items.length)
    (p : ℕ) (hp : p + 1 = stI items m) (c : Bool) : (word items)[p]? ≠ some (.bit c) := by
  intro h
  obtain ⟨m', tg, x, o, hm', ho, rfl, -⟩ := (word_bit_iff hwf p c).mp h
  have hm'' : m' < items.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hm'; cases hm'
  rw [List.getElem?_eq_getElem hm'', Option.some.injEq] at hm'
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · -- the token after a bit of an earlier item is in that item
    have h1 := stI_succ (items := items) m' hm''
    rw [hm'] at h1
    simp only [Item.block, List.length_append, List.length_map, List.length_singleton] at h1
    have h2 : stI items (m' + 1) ≤ stI items m := by
      rcases Nat.lt_or_ge (m' + 1) m with h | h
      · have := st_lt_st (items.map Item.block) h (by simpa using (by omega : m' + 1 < items.length))
          0 (by simp [block_length_pos])
        simp only [stI]; omega
      · have : m' + 1 = m := by omega
        subst this; rfl
    omega
  · omega
  · have := st_lt_st (items.map Item.block) hgt (by simpa using hm) 0 (by simp [block_length_pos])
    simp only [stI] at hp; omega

end Word

/-! ### Comparing two numbers -/

section Compare

variable {items : List (Item K)}

/-- One step backwards in two numbers at once, over equal bits. -/
def BitStep (W : List (Tok K)) (ab ab' : ℕ × ℕ) : Prop :=
  ab'.1 + 1 = ab.1 ∧ ab'.2 + 1 = ab.2 ∧ ∃ c, W[ab'.1]? = some (.bit c) ∧ W[ab'.2]? = some (.bit c)

/-- No bit precedes a position. -/
def StartOK (W : List (Tok K)) (a : ℕ) : Prop := ∀ z c, z + 1 = a → W[z]? ≠ some (.bit c)

theorem lt_of_getElem?_some {α : Type*} {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) :
    i < l.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h

theorem word_bit_at (hwf : ∀ it ∈ items, it.WF) {m : ℕ} {tg : Tag K} {x : ℕ}
    (hm : items[m]? = some (.num tg x)) (o : ℕ) (ho : o < x.bits.length) :
    (word items)[stI items m + o]? = some (.bit x.bits[o]) :=
  (word_bit_iff hwf _ _).mpr ⟨m, tg, x, o, hm, ho, rfl, rfl⟩

theorem bitStep_inv (hwf : ∀ it ∈ items, it.WF) {m m' : ℕ} {tg tg' : Tag K} {x x' : ℕ}
    (hm : items[m]? = some (.num tg x)) (hm' : items[m']? = some (.num tg' x')) {ab : ℕ × ℕ}
    (h : Relation.ReflTransGen (BitStep (word items)) (endP items m x, endP items m' x') ab) :
    ∃ d, d ≤ x.bits.length ∧ d ≤ x'.bits.length ∧ ab.1 = endP items m x - d ∧
      ab.2 = endP items m' x' - d ∧ ∀ e < d,
        x.bits[x.bits.length - 1 - e]? = x'.bits[x'.bits.length - 1 - e]? := by
  have hml := lt_of_getElem?_some hm
  have hml' := lt_of_getElem?_some hm'
  induction h with
  | refl => exact ⟨0, by omega, by omega, by simp, by simp, fun e he => absurd he (by omega)⟩
  | @tail ab ab' _ hs ih =>
    obtain ⟨d, hd, hd', ha, hb, heq⟩ := ih
    obtain ⟨h1, h2, c, hc1, hc2⟩ := hs
    simp only [endP] at ha hb
    have hlt : d < x.bits.length := by
      by_contra hc
      have : ab'.1 + 1 = stI items m := by omega
      exact not_bit_before_stI hwf m hml ab'.1 this c hc1
    have hlt' : d < x'.bits.length := by
      by_contra hc
      have : ab'.2 + 1 = stI items m' := by omega
      exact not_bit_before_stI hwf m' hml' ab'.2 this c hc2
    have e1 : ab'.1 = stI items m + (x.bits.length - 1 - d) := by omega
    have e2 : ab'.2 = stI items m' + (x'.bits.length - 1 - d) := by omega
    rw [e1, word_bit_at hwf hm _ (by omega), Option.some.injEq, Tok.bit.injEq] at hc1
    rw [e2, word_bit_at hwf hm' _ (by omega), Option.some.injEq, Tok.bit.injEq] at hc2
    refine ⟨d + 1, hlt, hlt', by simp only [endP]; omega, by simp only [endP]; omega,
      fun e he => ?_⟩
    rcases Nat.lt_or_ge e d with h | h
    · exact heq e h
    · have : e = d := by omega
      subst this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hc1, hc2]

theorem bitStep_path (hwf : ∀ it ∈ items, it.WF) {m m' : ℕ} {tg tg' : Tag K} {x : ℕ}
    (hm : items[m]? = some (.num tg x)) (hm' : items[m']? = some (.num tg' x)) :
    ∀ d ≤ x.bits.length, Relation.ReflTransGen (BitStep (word items))
      (endP items m x, endP items m' x) (endP items m x - d, endP items m' x - d)
  | 0, _ => by simp; exact .refl
  | d + 1, hd => by
    refine (bitStep_path hwf hm hm' d (by omega)).tail ⟨by simp only [endP]; omega,
      by simp only [endP]; omega, x.bits[x.bits.length - 1 - d]'(by omega), ?_, ?_⟩
    · have : endP items m x - (d + 1) = stI items m + (x.bits.length - 1 - d) := by
        simp only [endP]; omega
      rw [this, word_bit_at hwf hm _ (by omega)]
    · have : endP items m' x - (d + 1) = stI items m' + (x.bits.length - 1 - d) := by
        simp only [endP]; omega
      rw [this, word_bit_at hwf hm' _ (by omega)]

/-- **Two number occurrences have the same value** exactly when a backwards walk over equal bits
reaches the starts of both. -/
theorem eqv_iff (hwf : ∀ it ∈ items, it.WF) {m m' : ℕ} {tg tg' : Tag K} {x x' : ℕ}
    (hm : items[m]? = some (.num tg x)) (hm' : items[m']? = some (.num tg' x')) :
    (∃ a b, Relation.ReflTransGen (BitStep (word items)) (endP items m x, endP items m' x') (a, b) ∧
      StartOK (word items) a ∧ StartOK (word items) b) ↔ x = x' := by
  have hml := lt_of_getElem?_some hm
  have hml' := lt_of_getElem?_some hm'
  constructor
  · rintro ⟨a, b, hr, ha, hb⟩
    obtain ⟨d, hd, hd', ha', hb', heq⟩ := bitStep_inv hwf hm hm' hr
    simp only at ha' hb'
    subst ha' hb'
    have hL : d = x.bits.length := by
      by_contra hc
      exact ha (stI items m + (x.bits.length - 1 - d)) _ (by simp only [endP]; omega)
        (word_bit_at hwf hm _ (by omega))
    have hL' : d = x'.bits.length := by
      by_contra hc
      exact hb (stI items m' + (x'.bits.length - 1 - d)) _ (by simp only [endP]; omega)
        (word_bit_at hwf hm' _ (by omega))
    apply nat_bits_injective
    apply List.ext_getElem (by omega)
    intro j h1 h2
    have := heq (x.bits.length - 1 - j) (by omega)
    have e1 : x.bits.length - 1 - (x.bits.length - 1 - j) = j := by omega
    have e2 : x'.bits.length - 1 - (x.bits.length - 1 - j) = j := by omega
    rw [e1, e2, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    exact Option.some.inj this
  · rintro rfl
    refine ⟨_, _, bitStep_path hwf hm hm' x.bits.length le_rfl, ?_, ?_⟩
    · intro z c hz
      exact not_bit_before_stI hwf m hml z (by simp only [endP] at hz; omega) c
    · intro z c hz
      exact not_bit_before_stI hwf m' hml' z (by simp only [endP] at hz; omega) c

end Compare

end PGQ
