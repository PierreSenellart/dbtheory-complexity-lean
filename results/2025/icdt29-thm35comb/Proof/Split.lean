import Spec

/-!
# Cutting a token string at markers, position by position

`splitAtMarkers` described in terms of positions of the original string: segments
`seg l a b` and the first marker position `firstFrom P l a b`.
-/

namespace FCD

open Spec

/-- The token at position `i` (a default token past the end). -/
def tk (l : List Token) (i : ℕ) : Token := l.getD i (.univ, false)

/-- The kind of the token at position `i`. -/
def kk (l : List Token) (i : ℕ) : Kind := (tk l i).1

/-- The segment `[a, b)` of a list. -/
def seg {α : Type} (l : List α) (a b : ℕ) : List α := (l.drop a).take (b - a)

/-- The least position `j ∈ [a, b)` whose kind satisfies `P`, or `b` if there is none. -/
def firstFrom (P : Kind → Bool) (l : List Token) (a b : ℕ) : ℕ :=
  if a < b then (if P (kk l a) then a else firstFrom P l (a + 1) b) else b
termination_by b - a

/-- The positions in `[a, b)` whose kind satisfies `P`, in increasing order. -/
def posIn (P : Kind → Bool) (l : List Token) (a b : ℕ) : List ℕ :=
  (List.range' a (b - a)).filter fun i => P (kk l i)

theorem firstFrom_eq (P : Kind → Bool) (l : List Token) (a b : ℕ) :
    firstFrom P l a b = if a < b then (if P (kk l a) then a else firstFrom P l (a + 1) b) else b := by
  rw [firstFrom]

theorem firstFrom_of_ge {P : Kind → Bool} {l : List Token} {a b : ℕ} (h : b ≤ a) :
    firstFrom P l a b = b := by
  rw [firstFrom_eq]; simp [Nat.not_lt.mpr h]

theorem firstFrom_spec (P : Kind → Bool) (l : List Token) :
    ∀ (k a b : ℕ), b - a = k → a ≤ b →
      a ≤ firstFrom P l a b ∧ firstFrom P l a b ≤ b ∧
      (∀ j, a ≤ j → j < firstFrom P l a b → P (kk l j) = false) ∧
      (firstFrom P l a b < b → P (kk l (firstFrom P l a b)) = true)
  | 0, a, b, hk, hab => by
    have : b = a := by omega
    subst this
    rw [firstFrom_of_ge le_rfl]
    exact ⟨le_rfl, le_rfl, fun j h1 h2 => absurd h2 (by omega), fun h => absurd h (lt_irrefl _)⟩
  | k + 1, a, b, hk, hab => by
    have hlt : a < b := by omega
    rw [firstFrom_eq, if_pos hlt]
    by_cases hP : P (kk l a) = true
    · rw [if_pos hP]
      exact ⟨le_rfl, hab, fun j h1 h2 => absurd h2 (by omega), fun _ => hP⟩
    · rw [if_neg hP]
      obtain ⟨h1, h2, h3, h4⟩ := firstFrom_spec P l k (a + 1) b (by omega) (by omega)
      refine ⟨by omega, h2, fun j hj1 hj2 => ?_, h4⟩
      rcases Nat.eq_or_lt_of_le hj1 with h | h
      · subst h; simpa using hP
      · exact h3 j h hj2

theorem le_firstFrom {P : Kind → Bool} {l : List Token} {a b : ℕ} (h : a ≤ b) :
    a ≤ firstFrom P l a b := (firstFrom_spec P l _ a b rfl h).1

theorem firstFrom_le (P : Kind → Bool) (l : List Token) (a b : ℕ) :
    firstFrom P l a b ≤ b := by
  by_cases h : a ≤ b
  · exact (firstFrom_spec P l _ a b rfl h).2.1
  · rw [firstFrom_of_ge (by omega)]

theorem firstFrom_not {P : Kind → Bool} {l : List Token} {a b j : ℕ} (h1 : a ≤ j)
    (h2 : j < firstFrom P l a b) : P (kk l j) = false := by
  have hab : a ≤ b := by
    by_contra h; rw [firstFrom_of_ge (by omega)] at h2; omega
  exact (firstFrom_spec P l _ a b rfl hab).2.2.1 j h1 h2

theorem firstFrom_hit {P : Kind → Bool} {l : List Token} {a b : ℕ}
    (h : firstFrom P l a b < b) : P (kk l (firstFrom P l a b)) = true := by
  have hab : a ≤ b := by
    by_contra h'; rw [firstFrom_of_ge (by omega)] at h; omega
  exact (firstFrom_spec P l _ a b rfl hab).2.2.2 h

/-- Characterization of `firstFrom` by its defining properties. -/
theorem firstFrom_eq_of {P : Kind → Bool} {l : List Token} {a b d : ℕ} (had : a ≤ d) (hdb : d ≤ b)
    (hnot : ∀ j, a ≤ j → j < d → P (kk l j) = false) (hhit : d < b → P (kk l d) = true) :
    firstFrom P l a b = d := by
  have hab : a ≤ b := le_trans had hdb
  obtain ⟨h1, h2, h3, h4⟩ := firstFrom_spec P l _ a b rfl hab
  rcases lt_trichotomy (firstFrom P l a b) d with h | h | h
  · have := hnot _ h1 h
    rw [h4 (by omega)] at this
    exact absurd this (by decide)
  · exact h
  · have := h3 d had h
    rw [hhit (by omega)] at this
    exact absurd this (by decide)

theorem firstFrom_or {P Q : Kind → Bool} {l : List Token} {a b : ℕ} (hab : a ≤ b) :
    firstFrom P l a (firstFrom Q l a b) = firstFrom (fun κ => P κ || Q κ) l a b := by
  have hac : a ≤ firstFrom Q l a b := le_firstFrom hab
  have hcb : firstFrom Q l a b ≤ b := firstFrom_le _ _ _ _
  have had : a ≤ firstFrom P l a (firstFrom Q l a b) := le_firstFrom hac
  have hdc : firstFrom P l a (firstFrom Q l a b) ≤ firstFrom Q l a b := firstFrom_le _ _ _ _
  symm
  apply firstFrom_eq_of had (le_trans hdc hcb)
  · intro j hj1 hj2
    rw [Bool.or_eq_false_iff]
    exact ⟨firstFrom_not hj1 hj2, firstFrom_not (b := b) hj1 (by omega)⟩
  · intro hdb
    rcases Nat.eq_or_lt_of_le hdc with h | h
    · rw [h] at hdb ⊢
      rw [firstFrom_hit hdb, Bool.or_true]
    · rw [firstFrom_hit h, Bool.true_or]

theorem seg_of_ge {α : Type} (l : List α) {a b : ℕ} (h : b ≤ a) : seg l a b = [] := by
  simp [seg, Nat.sub_eq_zero_of_le h]

theorem seg_cons {α : Type} (l : List α) {a b : ℕ} (hab : a < b) (hb : b ≤ l.length) :
    seg l a b = l[a]'(by omega) :: seg l (a + 1) b := by
  unfold seg
  rw [List.drop_eq_getElem_cons (by omega)]
  have : b - a = (b - (a + 1)) + 1 := by omega
  rw [this, List.take_succ_cons]

theorem tk_eq {l : List Token} {i : ℕ} (h : i < l.length) : tk l i = l[i] := by
  simp [tk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem kk_eq {l : List Token} {i : ℕ} (h : i < l.length) : kk l i = l[i].1 := by
  simp [kk, tk_eq h]

theorem posIn_of_ge (P : Kind → Bool) (l : List Token) {a b : ℕ} (h : b ≤ a) :
    posIn P l a b = [] := by
  simp [posIn, Nat.sub_eq_zero_of_le h]

theorem posIn_cons (P : Kind → Bool) (l : List Token) {a b : ℕ} (hab : a < b) :
    posIn P l a b = if P (kk l a) then a :: posIn P l (a + 1) b else posIn P l (a + 1) b := by
  unfold posIn
  have : b - a = (b - (a + 1)) + 1 := by omega
  rw [this, List.range'_succ]
  simp only [List.filter_cons]

theorem mem_posIn {P : Kind → Bool} {l : List Token} {a b i : ℕ} :
    i ∈ posIn P l a b ↔ a ≤ i ∧ i < b ∧ P (kk l i) = true := by
  simp only [posIn, List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩

/-- **Cutting a segment at markers**, position by position. -/
theorem split_seg (P : Kind → Bool) (l : List Token) :
    ∀ (k a b : ℕ), b - a = k → b ≤ l.length →
      splitAtMarkers P (seg l a b) =
        (seg l a (firstFrom P l a b),
          (posIn P l a b).map fun i => (kk l i, seg l (i + 1) (firstFrom P l (i + 1) b)))
  | 0, a, b, hk, hb => by
    have hba : b ≤ a := by omega
    rw [firstFrom_of_ge hba, posIn_of_ge P l hba, seg_of_ge l hba]
    rfl
  | k + 1, a, b, hk, hb => by
    have hab : a < b := by omega
    have ih := split_seg P l k (a + 1) b (by omega) hb
    have hkk : kk l a = l[a].1 := kk_eq (by omega)
    rw [seg_cons l hab hb, splitAtMarkers, ih, posIn_cons P l hab, firstFrom_eq P l a b, if_pos hab, ← hkk]
    by_cases hP : P (kk l a) = true
    · rw [if_pos hP, if_pos hP, if_pos hP, seg_of_ge l le_rfl, List.map_cons]
    · rw [if_neg hP, if_neg hP, if_neg hP]
      have h1 : a + 1 ≤ firstFrom P l (a + 1) b := le_firstFrom (by omega)
      rw [seg_cons l (a := a) (b := firstFrom P l (a + 1) b) (by omega) (le_trans (firstFrom_le _ _ _ _) hb)]

theorem seg_full {α : Type} (l : List α) : seg l 0 l.length = l := by
  simp [seg]

end FCD
