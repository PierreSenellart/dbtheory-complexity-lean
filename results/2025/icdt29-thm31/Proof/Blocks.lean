import Mathlib

/-!
# Positions in a concatenation of blocks

For `l.flatMap f`, the index of the `d`-th element of the `m`-th block is `bstart f l m + d`.
-/

namespace FCD

variable {α β : Type} (f : α → List β)

/-- The index at which the `m`-th block of `l.flatMap f` begins. -/
def bstart (l : List α) (m : ℕ) : ℕ := ((l.take m).flatMap f).length

@[simp] theorem bstart_zero (l : List α) : bstart f l 0 = 0 := by simp [bstart]

@[simp] theorem bstart_cons_succ (x : α) (l : List α) (m : ℕ) :
    bstart f (x :: l) (m + 1) = (f x).length + bstart f l m := by
  simp [bstart, List.take_succ_cons]

theorem bstart_succ (l : List α) (m : ℕ) (hm : m < l.length) :
    bstart f l (m + 1) = bstart f l m + (f l[m]).length := by
  induction l generalizing m with
  | nil => simp at hm
  | cons x l ih =>
    cases m with
    | zero => simp [bstart]
    | succ m =>
      rw [bstart_cons_succ, bstart_cons_succ, ih m (by simpa using hm)]
      simp [Nat.add_assoc]

theorem bstart_mono (l : List α) {m m' : ℕ} (h : m ≤ m') : bstart f l m ≤ bstart f l m' := by
  unfold bstart
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.take_append_drop m (l.take (m + k)), List.take_take, Nat.min_eq_left (by omega),
    List.flatMap_append, List.length_append]
  omega

theorem getElem_flatMap_bstart (l : List α) (m d : ℕ) (hm : m < l.length)
    (hd : d < (f l[m]).length) (h : bstart f l m + d < (l.flatMap f).length) :
    (l.flatMap f)[bstart f l m + d] = (f l[m])[d] := by
  induction l generalizing m with
  | nil => simp at hm
  | cons x l ih =>
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero] at hd ⊢
      simp only [bstart_zero, Nat.zero_add, List.flatMap_cons]
      rw [List.getElem_append_left hd]
    | succ m =>
      simp only [List.getElem_cons_succ] at hd ⊢
      simp only [bstart_cons_succ, List.flatMap_cons]
      rw [List.getElem_append_right (by omega)]
      have hm' : m < l.length := by simpa using hm
      have := ih m hm' hd (by
        simp only [bstart_cons_succ, List.flatMap_cons, List.length_append] at h; omega)
      simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
      rw [this]

theorem bstart_add_lt (l : List α) (m d : ℕ) (hm : m < l.length) (hd : d < (f l[m]).length) :
    bstart f l m + d < (l.flatMap f).length := by
  have h1 := bstart_succ f l m hm
  have h2 : bstart f l (m + 1) ≤ bstart f l l.length := bstart_mono f l (by omega)
  have h3 : bstart f l l.length = (l.flatMap f).length := by simp [bstart]
  omega

theorem exists_bstart (l : List α) (i : ℕ) (hi : i < (l.flatMap f).length) :
    ∃ m d, ∃ hm : m < l.length, d < (f l[m]).length ∧ i = bstart f l m + d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    by_cases hx : i < (f x).length
    · exact ⟨0, i, by simp, by simpa using hx, by simp⟩
    · simp only [List.flatMap_cons, List.length_append] at hi
      obtain ⟨m, d, hm, hd, he⟩ := ih (i - (f x).length) (by omega)
      refine ⟨m + 1, d, by simpa using hm, by simpa using hd, ?_⟩
      rw [bstart_cons_succ]
      omega

/-- Comparing two positions given by blocks and offsets. -/
theorem bstart_add_lt_iff (l : List α) {m m' d d' : ℕ} (hm : m < l.length) (hm' : m' < l.length)
    (hd : d < (f l[m]).length) (hd' : d' < (f l[m']).length) :
    bstart f l m + d < bstart f l m' + d' ↔ m < m' ∨ (m = m' ∧ d < d') := by
  constructor
  · intro h
    rcases lt_trichotomy m m' with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by omega⟩
    · have h1 := bstart_succ f l m' hm'
      have h2 : bstart f l (m' + 1) ≤ bstart f l m := bstart_mono f l hgt
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have h1 := bstart_succ f l m hm
      have h2 : bstart f l (m + 1) ≤ bstart f l m' := bstart_mono f l h
      omega
    · omega

theorem bstart_add_inj (l : List α) {m m' d d' : ℕ} (hm : m < l.length) (hm' : m' < l.length)
    (hd : d < (f l[m]).length) (hd' : d' < (f l[m']).length)
    (h : bstart f l m + d = bstart f l m' + d') : m = m' ∧ d = d' := by
  rcases lt_trichotomy m m' with hlt | rfl | hgt
  · have := (bstart_add_lt_iff f l hm hm' hd hd').mpr (Or.inl hlt); omega
  · exact ⟨rfl, by omega⟩
  · have := (bstart_add_lt_iff f l hm' hm hd' hd).mpr (Or.inl hgt); omega

end FCD
