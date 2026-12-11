import Mathlib

/-!
# Lists of blocks joined by separators

`sepJoin bs s` is the concatenation of the blocks `b ++ [s]`. We locate the blocks and the
separators by position.
-/

namespace Proof

variable {α : Type}

/-- The blocks, each followed by the separator. -/
def sepJoin (bs : List (List α)) (s : α) : List α := bs.flatMap (· ++ [s])

/-- The position of the block `t`. -/
def bstart (bs : List (List α)) (t : ℕ) : ℕ := ((bs.take t).map (·.length + 1)).sum

@[simp] theorem sepJoin_nil (s : α) : sepJoin ([] : List (List α)) s = [] := rfl

theorem sepJoin_cons (b : List α) (bs : List (List α)) (s : α) :
    sepJoin (b :: bs) s = b ++ s :: sepJoin bs s := by
  simp [sepJoin]

@[simp] theorem bstart_zero (bs : List (List α)) : bstart bs 0 = 0 := by simp [bstart]

theorem bstart_cons_succ (b : List α) (bs : List (List α)) (t : ℕ) :
    bstart (b :: bs) (t + 1) = b.length + 1 + bstart bs t := by
  simp [bstart]

theorem length_sepJoin (bs : List (List α)) (s : α) :
    (sepJoin bs s).length = bstart bs bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [sepJoin_cons, List.length_cons, bstart_cons_succ]
    simp [ih]; omega

theorem bstart_mono (bs : List (List α)) {t u : ℕ} (h : t ≤ u) : bstart bs t ≤ bstart bs u := by
  induction bs generalizing t u with
  | nil => simp [bstart]
  | cons b bs ih =>
    cases t with
    | zero => simp
    | succ t =>
      cases u with
      | zero => omega
      | succ u => rw [bstart_cons_succ, bstart_cons_succ]; have := ih (t := t) (u := u) (by omega)
                  omega

theorem bstart_succ (bs : List (List α)) {t : ℕ} (ht : t < bs.length) :
    bstart bs (t + 1) = bstart bs t + bs[t].length + 1 := by
  induction bs generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero => simp [bstart]
    | succ t =>
      rw [bstart_cons_succ, bstart_cons_succ, ih (by simpa using ht)]
      simp; omega

theorem getElem?_sepJoin_block (bs : List (List α)) (s : α) {t : ℕ} (ht : t < bs.length)
    {d : ℕ} (hd : d < bs[t].length) :
    (sepJoin bs s)[bstart bs t + d]? = bs[t][d]? := by
  induction bs generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    rw [sepJoin_cons]
    cases t with
    | zero =>
      simp only [bstart_zero, Nat.zero_add, List.getElem_cons_zero] at hd ⊢
      rw [List.getElem?_append_left hd]
    | succ t =>
      rw [bstart_cons_succ, List.getElem?_append_right (by omega)]
      simp only [List.getElem_cons_succ] at hd ⊢
      rw [show b.length + 1 + bstart bs t + d - b.length = (bstart bs t + d) + 1 by omega,
        List.getElem?_cons_succ]
      exact ih (by simpa using ht) hd

theorem getElem?_sepJoin_sep (bs : List (List α)) (s : α) {t : ℕ} (ht : t < bs.length) :
    (sepJoin bs s)[bstart bs t + bs[t].length]? = some s := by
  induction bs generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    rw [sepJoin_cons]
    cases t with
    | zero => simp
    | succ t =>
      have ht' : t < bs.length := by simpa using ht
      rw [bstart_cons_succ, List.getElem?_append_right (by omega)]
      simp only [List.getElem_cons_succ]
      rw [show b.length + 1 + bstart bs t + bs[t].length - b.length =
        (bstart bs t + bs[t].length) + 1 by omega, List.getElem?_cons_succ]
      exact ih ht'

/-- Every position of a separator-joined list is in some block, or is its separator. -/
theorem exists_block (bs : List (List α)) (s : α) {q : ℕ} (hq : q < (sepJoin bs s).length) :
    ∃ t, ∃ ht : t < bs.length, bstart bs t ≤ q ∧ q ≤ bstart bs t + bs[t].length := by
  induction bs generalizing q with
  | nil => simp at hq
  | cons b bs ih =>
    rw [sepJoin_cons] at hq
    by_cases h : q ≤ b.length
    · exact ⟨0, by simp, by simp, by simpa using h⟩
    · simp only [List.length_append, List.length_cons] at hq
      obtain ⟨t, ht, h1, h2⟩ := ih (q := q - (b.length + 1)) (by omega)
      refine ⟨t + 1, by simpa using ht, ?_, ?_⟩
      · rw [bstart_cons_succ]; omega
      · rw [bstart_cons_succ]; simp only [List.getElem_cons_succ]; omega

/-- The separators are exactly at the ends of the blocks. -/
theorem sep_iff (bs : List (List α)) (s : α) (hs : ∀ b ∈ bs, s ∉ b) (q : ℕ) :
    (sepJoin bs s)[q]? = some s ↔ ∃ t, ∃ ht : t < bs.length, q = bstart bs t + bs[t].length := by
  constructor
  · intro h
    have hq : q < (sepJoin bs s).length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
    obtain ⟨t, ht, h1, h2⟩ := exists_block bs s hq
    refine ⟨t, ht, ?_⟩
    by_contra hne
    have hd : q - bstart bs t < bs[t].length := by omega
    have := getElem?_sepJoin_block bs s ht hd
    rw [show bstart bs t + (q - bstart bs t) = q by omega, h] at this
    exact hs _ (List.getElem_mem ht) (List.mem_of_getElem? this.symm)
  · rintro ⟨t, ht, rfl⟩
    exact getElem?_sepJoin_sep bs s ht

theorem bstart_lt_of_lt (bs : List (List α)) {t u : ℕ} (htu : t < u) (hu : u ≤ bs.length) :
    bstart bs t < bstart bs u := by
  have h1 := bstart_succ bs (t := t) (by omega)
  have h2 := bstart_mono bs (show t + 1 ≤ u by omega)
  omega

theorem bstart_lt_iff (bs : List (List α)) {t u : ℕ} (ht : t ≤ bs.length) (hu : u ≤ bs.length) :
    bstart bs t < bstart bs u ↔ t < u := by
  constructor
  · intro h; by_contra hc; have := bstart_mono bs (show u ≤ t by omega); omega
  · intro h; exact bstart_lt_of_lt bs h hu

theorem bstart_inj (bs : List (List α)) {t u : ℕ} (ht : t ≤ bs.length) (hu : u ≤ bs.length)
    (h : bstart bs t = bstart bs u) : t = u := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · have := (bstart_lt_iff bs ht hu).2 h'; omega
  · have := (bstart_lt_iff bs hu ht).2 h'; omega

/-! ### Versions with `getD` -/

theorem getD_eq_getElem' (bs : List (List α)) {t : ℕ} (ht : t < bs.length) :
    bs.getD t [] = bs[t] := by simp [List.getD_eq_getElem?_getD, ht]

theorem bstart_succ' (bs : List (List α)) {t : ℕ} (ht : t < bs.length) :
    bstart bs (t + 1) = bstart bs t + (bs.getD t []).length + 1 := by
  rw [getD_eq_getElem' bs ht]; exact bstart_succ bs ht

theorem getElem?_sepJoin_block' (bs : List (List α)) (s : α) {t : ℕ} (ht : t < bs.length)
    {d : ℕ} (hd : d < (bs.getD t []).length) :
    (sepJoin bs s)[bstart bs t + d]? = (bs.getD t [])[d]? := by
  rw [getD_eq_getElem' bs ht] at hd ⊢; exact getElem?_sepJoin_block bs s ht hd

theorem getElem?_sepJoin_sep' (bs : List (List α)) (s : α) {t : ℕ} (ht : t < bs.length) :
    (sepJoin bs s)[bstart bs t + (bs.getD t []).length]? = some s := by
  rw [getD_eq_getElem' bs ht]; exact getElem?_sepJoin_sep bs s ht

theorem sep_iff' (bs : List (List α)) (s : α) (hs : ∀ b ∈ bs, s ∉ b) (q : ℕ) :
    (sepJoin bs s)[q]? = some s ↔ ∃ t < bs.length, q = bstart bs t + (bs.getD t []).length := by
  rw [sep_iff bs s hs]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by rw [getD_eq_getElem' bs ht]⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by rw [getD_eq_getElem' bs ht]⟩

theorem exists_block' (bs : List (List α)) (s : α) {q : ℕ} (hq : q < (sepJoin bs s).length) :
    ∃ t < bs.length, bstart bs t ≤ q ∧ q ≤ bstart bs t + (bs.getD t []).length := by
  obtain ⟨t, ht, h1, h2⟩ := exists_block bs s hq
  exact ⟨t, ht, h1, by rw [getD_eq_getElem' bs ht]; exact h2⟩

theorem bstart_length_le (bs : List (List α)) {t : ℕ} (ht : t < bs.length) :
    bstart bs t + (bs.getD t []).length < bstart bs bs.length := by
  have := bstart_succ' bs ht
  have := bstart_mono bs (show t + 1 ≤ bs.length by omega)
  omega

end Proof
