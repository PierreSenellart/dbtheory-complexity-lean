import Proof.Walk

/-!
# Sibling lists and names
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- The digits of the marker at `m`. -/
def digs (l : List Token) (m : ℕ) : List ℕ := List.range' (m + 1) (digEnd l m - (m + 1))

/-- The head markers of the rule at `r`. -/
def heads (l : List Token) (r : ℕ) : List ℕ := posIn (· == .head) l (r + 1) (nextTop l r)

/-- The argument markers of the atom at `q`. -/
def args (l : List Token) (q : ℕ) : List ℕ := posIn (· == .arg) l (q + 1) (atomEnd l q)

/-- The atom markers of the rule at `r`. -/
def atoms (l : List Token) (r : ℕ) : List ℕ := posIn isAtomK l (r + 1) (nextTop l r)

/-- The symbol markers of the atom at `q`. -/
def syms (l : List Token) (q : ℕ) : List ℕ := posIn isSymK l (q + 1) (atomEnd l q)

theorem mem_digs {m d : ℕ} : d ∈ digs l m ↔ m < d ∧ d < digEnd l m := by
  simp only [digs, List.mem_range'_1]; omega

theorem mem_heads {r h : ℕ} (hr : kk l r = .rule) : h ∈ heads l r ↔ kd l .head h ∧ InRule l r h := by
  rw [heads, mem_posIn, inRule_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [beq_iff_eq] at h3
    exact ⟨⟨lt_of_lt_of_le h2 (nextTop_le r), h3⟩, hr, by omega, h2⟩
  · rintro ⟨⟨-, h1⟩, -, h2, h3⟩
    exact ⟨by omega, h3, by rw [h1]; rfl⟩

theorem mem_args {q y : ℕ} (hq : isAtomK (kk l q) = true) :
    y ∈ args l q ↔ kd l .arg y ∧ InAtom l q y := by
  rw [args, mem_posIn, inAtom_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [beq_iff_eq] at h3
    exact ⟨⟨lt_of_lt_of_le h2 (firstFrom_le _ _ _ _), h3⟩, hq, by omega, h2⟩
  · rintro ⟨⟨-, h1⟩, -, h2, h3⟩
    exact ⟨by omega, h3, by rw [h1]; rfl⟩

theorem mem_atoms {r a : ℕ} (hr : kk l r = .rule) : a ∈ atoms l r ↔ kp l isAtomK a ∧ InRule l r a := by
  rw [atoms, mem_posIn, inRule_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨lt_of_lt_of_le h2 (nextTop_le r), h3⟩, hr, by omega, h2⟩
  · rintro ⟨⟨-, h1⟩, -, h2, h3⟩
    exact ⟨by omega, h3, h1⟩

theorem mem_syms {q s : ℕ} (hq : isAtomK (kk l q) = true) :
    s ∈ syms l q ↔ kp l isSymK s ∧ InAtom l q s := by
  rw [syms, mem_posIn, inAtom_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨lt_of_lt_of_le h2 (firstFrom_le _ _ _ _), h3⟩, hq, by omega, h2⟩
  · rintro ⟨⟨-, h1⟩, -, h2, h3⟩
    exact ⟨by omega, h3, h1⟩

theorem posIn_sorted (P : Kind → Bool) (a b : ℕ) : (posIn P l a b).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_range' (s := a) (n := b - a))

theorem posIn_nodup (P : Kind → Bool) (a b : ℕ) : (posIn P l a b).Nodup :=
  (posIn_sorted P a b).imp ne_of_lt

/-! ### The three kinds of sibling classes -/

theorem item_digit_iff {p m : ℕ} (hp : (kk l p).IsMarker = false) : Item l p m ↔ DigOf l m p := by
  constructor
  · rintro (h | ⟨hk, -⟩ | ⟨hk, -⟩)
    · exact h
    · rw [hk] at hp; exact absurd hp (by decide)
    · rw [hk] at hp; exact absurd hp (by decide)
  · exact Or.inl

theorem sibList_digs {m : ℕ} (hm : (kk l m).IsMarker = true) (hne : digs l m ≠ []) :
    SibList l (digs l m) where
  ne := hne
  sorted := List.pairwise_lt_range'
  item p hp := by
    have hml : m < l.length := by
      have := (mem_digs.mp hp).1; have := (mem_digs.mp hp).2; have := digEnd_le (l := l) m; omega
    exact ⟨m, hml, Or.inl (digOf_iff.mpr ⟨hm, mem_digs.mp hp⟩)⟩
  sib p hp p' := by
    have hd : DigOf l m p := digOf_iff.mpr ⟨hm, mem_digs.mp hp⟩
    have hpm := digOf_not_marker hd
    constructor
    · rintro ⟨m', -, h1, h2, h3⟩
      rw [hpm] at h3
      have h2' := (item_digit_iff hpm).mp h2
      have := digOf_unique hd h2'
      subst this
      exact mem_digs.mpr (digOf_iff.mp ((item_digit_iff h3).mp h1)).2
    · intro hp'
      have hd' : DigOf l m p' := digOf_iff.mpr ⟨hm, mem_digs.mp hp'⟩
      exact ⟨m, by have := item_lt (Or.inl hd : Item l p m); exact this.2, Or.inl hd', Or.inl hd,
        by rw [digOf_not_marker hd', hpm]⟩

theorem sibList_heads {r : ℕ} (hr : kk l r = .rule) (hne : heads l r ≠ []) :
    SibList l (heads l r) where
  ne := hne
  sorted := posIn_sorted _ _ _
  item p hp := by
    obtain ⟨⟨-, h1⟩, h2⟩ := (mem_heads hr).mp hp
    exact ⟨r, by have := h2.2.1; have := h2.2.2.1; omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  sib p hp p' := by
    obtain ⟨⟨-, h1⟩, h2⟩ := (mem_heads hr).mp hp
    constructor
    · rintro ⟨m', -, i1, i2, i3⟩
      have hm' : m' = r := by
        rcases i2 with i2 | ⟨-, i2⟩ | ⟨hk, -⟩
        · have := digOf_not_marker i2; rw [h1] at this; exact absurd this (by decide)
        · exact inRule_unique i2 h2
        · rw [h1] at hk; exact absurd hk (by decide)
      subst hm'
      rw [h1] at i3
      rcases i1 with i1 | ⟨k1, i1⟩ | ⟨-, hk, -⟩
      · rw [digOf_not_marker i1] at i3; exact absurd i3 (by decide)
      · exact (mem_heads hr).mpr ⟨⟨i1.2.2.1, k1⟩, i1⟩
      · rw [hr] at hk; exact absurd hk (by decide)
    · intro hp'
      obtain ⟨⟨-, k1⟩, i1⟩ := (mem_heads hr).mp hp'
      exact ⟨r, by have := h2.2.1; have := h2.2.2.1; omega, Or.inr (Or.inl ⟨k1, i1⟩),
        Or.inr (Or.inl ⟨h1, h2⟩), by rw [k1, h1]⟩

theorem sibList_args {q : ℕ} (hq : kk l q = .relAtom) (hne : args l q ≠ []) :
    SibList l (args l q) where
  ne := hne
  sorted := posIn_sorted _ _ _
  item p hp := by
    obtain ⟨⟨-, h1⟩, h2⟩ := (mem_args (by rw [hq]; rfl)).mp hp
    exact ⟨q, by have := h2.2.1; have := h2.2.2.1; omega, Or.inr (Or.inr ⟨h1, hq, h2⟩)⟩
  sib p hp p' := by
    have hqa : isAtomK (kk l q) = true := by rw [hq]; rfl
    obtain ⟨⟨-, h1⟩, h2⟩ := (mem_args hqa).mp hp
    constructor
    · rintro ⟨m', -, i1, i2, i3⟩
      have hm' : m' = q := by
        rcases i2 with i2 | ⟨hk, -⟩ | ⟨-, -, i2⟩
        · have := digOf_not_marker i2; rw [h1] at this; exact absurd this (by decide)
        · rw [h1] at hk; exact absurd hk (by decide)
        · exact inAtom_unique i2 h2
      subst hm'
      rw [h1] at i3
      rcases i1 with i1 | ⟨-, i1⟩ | ⟨k1, -, i1⟩
      · rw [digOf_not_marker i1] at i3; exact absurd i3 (by decide)
      · rw [i1.1] at hq; exact absurd hq (by decide)
      · exact (mem_args hqa).mpr ⟨⟨i1.2.2.1, k1⟩, i1⟩
    · intro hp'
      obtain ⟨⟨-, k1⟩, i1⟩ := (mem_args hqa).mp hp'
      exact ⟨q, by have := h2.2.1; have := h2.2.2.1; omega, Or.inr (Or.inr ⟨k1, hq, i1⟩),
        Or.inr (Or.inr ⟨h1, hq, h2⟩), by rw [k1, h1]⟩

/-- `D` relates two members of sibling classes exactly when their indices agree. -/
theorem dok_mem {D : ℕ → ℕ → Prop} (hD : DOK l D) {L1 L2 : List ℕ} (h1 : SibList l L1)
    (h2 : SibList l L2) {p q : ℕ} (hp : p ∈ L1) (hq : q ∈ L2) :
    D p q ↔ L1.idxOf p = L2.idxOf q := by
  have hi := List.idxOf_lt_length_of_mem hp
  have hj := List.idxOf_lt_length_of_mem hq
  have := dok_get hD h1 h2 _ _ hi hj
  rwa [List.getElem_idxOf, List.getElem_idxOf] at this

theorem idxOf_range' {a k i : ℕ} (h : a ≤ i) (h' : i < a + k) : (List.range' a k).idxOf i = i - a := by
  have hmem : i ∈ List.range' a k := List.mem_range'_1.mpr ⟨h, h'⟩
  have hlt := List.idxOf_lt_length_of_mem hmem
  have hget := List.getElem_idxOf hlt
  rw [List.getElem_range'_1] at hget
  rw [List.length_range'] at hlt
  omega

theorem dok_digits {D : ℕ → ℕ → Prop} (hD : DOK l D) {m1 m2 d1 d2 : ℕ} (h1 : DigOf l m1 d1)
    (h2 : DigOf l m2 d2) : D d1 d2 ↔ d1 - m1 = d2 - m2 := by
  have hm1 := digOf_iff.mp h1
  have hm2 := digOf_iff.mp h2
  have hmem1 : d1 ∈ digs l m1 := mem_digs.mpr hm1.2
  have hmem2 : d2 ∈ digs l m2 := mem_digs.mpr hm2.2
  rw [dok_mem hD (sibList_digs hm1.1 (List.ne_nil_of_mem hmem1))
    (sibList_digs hm2.1 (List.ne_nil_of_mem hmem2)) hmem1 hmem2, digs, digs,
    idxOf_range' (by omega) (by omega), idxOf_range' (by omega) (by omega)]
  omega

/-! ### Names -/

theorem seg_getD {α : Type} (l : List α) {a b i : ℕ} (hb : b ≤ l.length) (x : α) :
    (seg l a b).getD i x = if a + i < b then l.getD (a + i) x else x := by
  unfold seg
  split
  · rename_i h
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
    simp
  · rename_i h
    rw [List.getD_eq_default _ _ (by simp; omega)]

/-- The `i`-th digit of the number at marker `m`. -/
def bitAt (l : List Token) (m i : ℕ) : Bool := decide (m + 1 + i < digEnd l m) && (tk l (m + 1 + i)).2

theorem bits_getD (m i : ℕ) :
    ((seg l (m + 1) (digEnd l m)).map Prod.snd).getD i false = bitAt l m i := by
  show (List.map Prod.snd _).getD i (Prod.snd ((Kind.univ, false) : Token)) = _
  rw [List.getD_map]
  rw [seg_getD l (digEnd_le m)]
  unfold bitAt
  split
  · rename_i h
    simp only [h, decide_true, Bool.true_and]
    rfl
  · rename_i h
    simp [h]

theorem nameAt_eq_iff (m1 m2 : ℕ) : nameAt l m1 = nameAt l m2 ↔ ∀ i, bitAt l m1 i = bitAt l m2 i := by
  unfold nameAt numVal
  rw [bitsVal_eq_iff]
  simp only [bits_getD]

theorem bitAt_true {m i : ℕ} (hm : (kk l m).IsMarker = true) :
    bitAt l m i = true ↔ DigOf l m (m + 1 + i) ∧ bt l (m + 1 + i) := by
  unfold bitAt bt
  rw [Bool.and_eq_true, decide_eq_true_eq, digOf_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨hm, by omega, h1⟩, h2⟩
  · rintro ⟨⟨-, -, h1⟩, h2⟩; exact ⟨h1, h2⟩

/-- **Name equality** is read by `NameEq` once `D` is the index correspondence. -/
theorem nameEq_iff {D : ℕ → ℕ → Prop} (hD : DOK l D) {m1 m2 : ℕ}
    (hm1 : (kk l m1).IsMarker = true) (hm2 : (kk l m2).IsMarker = true) :
    NameEq l D m1 m2 ↔ nameAt l m1 = nameAt l m2 := by
  rw [nameAt_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩ i
    apply Bool.eq_iff_iff.mpr
    rw [bitAt_true hm1, bitAt_true hm2]
    constructor
    · rintro ⟨hd, hb⟩
      obtain ⟨d', -, hd', hD', hb'⟩ := h1 _ (digOf_lt hd) hd hb
      have := (dok_digits hD hd hd').mp hD'
      have hd'2 := hd'.2.1
      rw [show d' = m2 + 1 + i by omega] at hd' hb'
      exact ⟨hd', hb'⟩
    · rintro ⟨hd, hb⟩
      obtain ⟨d', -, hd', hD', hb'⟩ := h2 _ (digOf_lt hd) hd hb
      have := (dok_digits hD hd' hd).mp hD'
      have hd'2 := hd'.2.1
      rw [show d' = m1 + 1 + i by omega] at hd' hb'
      exact ⟨hd', hb'⟩
  · intro h
    constructor
    · intro d _ hd hb
      have hdm := hd.2.1
      have hb1 : bitAt l m1 (d - m1 - 1) = true := by
        rw [bitAt_true hm1, show m1 + 1 + (d - m1 - 1) = d by omega]; exact ⟨hd, hb⟩
      rw [h, bitAt_true hm2] at hb1
      refine ⟨_, digOf_lt hb1.1, hb1.1, (dok_digits hD hd hb1.1).mpr (by omega), hb1.2⟩
    · intro d _ hd hb
      have hdm := hd.2.1
      have hb1 : bitAt l m2 (d - m2 - 1) = true := by
        rw [bitAt_true hm2, show m2 + 1 + (d - m2 - 1) = d by omega]; exact ⟨hd, hb⟩
      rw [← h, bitAt_true hm1] at hb1
      refine ⟨_, digOf_lt hb1.1, hb1.1, (dok_digits hD hb1.1 hd).mpr (by omega), hb1.2⟩

end FCD
