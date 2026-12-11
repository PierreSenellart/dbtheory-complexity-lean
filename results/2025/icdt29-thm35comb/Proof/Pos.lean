import Proof.ViewMain

/-!
# Position-level predicates on a token string

All predicates are stated on natural-number positions of `l`, in the shape of the first-order
formulas that define them (bounded quantifiers), together with their meaning.
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- `d` is a digit (or tick) of the marker `m`. -/
def DigOf (l : List Token) (m d : ℕ) : Prop :=
  (kk l m).IsMarker = true ∧ m < d ∧ d < l.length ∧
    ∀ z, m < z → z ≤ d → (kk l z).IsMarker = false

/-- `o` lies inside the rule whose marker is `r`. -/
def InRule (l : List Token) (r o : ℕ) : Prop :=
  kk l r = .rule ∧ r < o ∧ o < l.length ∧ ∀ z, r < z → z ≤ o → IsTop (kk l z) = false

/-- `s` lies inside the atom whose marker is `q`. -/
def InAtom (l : List Token) (q s : ℕ) : Prop :=
  isAtomK (kk l q) = true ∧ q < s ∧ s < l.length ∧
    ∀ z, q < z → z ≤ s → isAtomEndK (kk l z) = false

/-- `p` is an item of `m`: a digit of the marker `m`, a head marker of the rule `m`, or an
argument marker of the relation atom `m`. -/
def Item (l : List Token) (p m : ℕ) : Prop :=
  DigOf l m p ∨ (kk l p = .head ∧ InRule l m p) ∨ (kk l p = .arg ∧ kk l m = .relAtom ∧ InAtom l m p)

/-- `p'` and `p` are items of the same kind of the same parent. -/
def Sib (l : List Token) (p' p : ℕ) : Prop :=
  ∃ m, m < l.length ∧ Item l p' m ∧ Item l p m ∧ (kk l p').IsMarker = (kk l p).IsMarker

def IsItem (l : List Token) (p : ℕ) : Prop := ∃ m, m < l.length ∧ Item l p m

def FirstI (l : List Token) (p : ℕ) : Prop :=
  IsItem l p ∧ ∀ p', p' < l.length → Sib l p' p → ¬ p' < p

def PrevI (l : List Token) (p' p : ℕ) : Prop :=
  Sib l p' p ∧ p' < p ∧ ∀ z, z < l.length → Sib l z p → ¬ (p' < z ∧ z < p)

/-- The defining property of the index correspondence `D`. -/
def DOK (l : List Token) (D : ℕ → ℕ → Prop) : Prop :=
  ∀ p, p < l.length → ∀ q, q < l.length → (D p q ↔ (IsItem l p ∧ IsItem l q ∧
    ((FirstI l p ∧ FirstI l q) ∨
      ∃ p', p' < l.length ∧ ∃ q', q' < l.length ∧ PrevI l p' p ∧ PrevI l q' q ∧ D p' q')))

/-! ### Meaning of the containment predicates -/

theorem digOf_iff {m d : ℕ} :
    DigOf l m d ↔ (kk l m).IsMarker = true ∧ m < d ∧ d < digEnd l m := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_⟩
    by_contra h
    push Not at h
    have hle : digEnd l m < l.length := by omega
    have := h4 (digEnd l m) (m_lt_digEnd_le m (by omega)).1 h
    rw [marker_digEnd hle] at this; exact absurd this (by decide)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, lt_of_lt_of_le h3 (digEnd_le m), fun z hz1 hz2 =>
      not_marker_of_lt_digEnd hz1 (by omega)⟩

theorem inRule_iff {r o : ℕ} : InRule l r o ↔ kk l r = .rule ∧ r < o ∧ o < nextTop l r := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, lt_nextTop_of h2 (fun j hj1 hj2 => h4 j (by omega) hj2) h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, lt_of_lt_of_le h3 (nextTop_le r), fun z hz1 hz2 =>
      not_top_of_lt_nextTop (r := r) (by omega) (by omega)⟩

theorem lt_atomEnd_of {q i : ℕ} (h1 : q < i)
    (h2 : ∀ j, q + 1 ≤ j → j ≤ i → isAtomEndK (kk l j) = false) (hi : i < l.length) :
    i < atomEnd l q := by
  unfold atomEnd
  rw [firstFrom_skip' (c := i + 1) (by omega) (by omega) (fun j h1 h2' => h2 j h1 (by omega))]
  exact le_firstFrom (by omega)

theorem inAtom_iff {q s : ℕ} :
    InAtom l q s ↔ isAtomK (kk l q) = true ∧ q < s ∧ s < atomEnd l q := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, lt_atomEnd_of h2 (fun j hj1 hj2 => h4 j (by omega) hj2) h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, lt_of_lt_of_le h3 (firstFrom_le _ _ _ _), fun z hz1 hz2 =>
      firstFrom_not (b := l.length) (show q + 1 ≤ z by omega) (show z < atomEnd l q by omega)⟩

theorem digOf_lt {m d : ℕ} (h : DigOf l m d) : d < l.length := h.2.2.1
theorem inRule_lt {r o : ℕ} (h : InRule l r o) : o < l.length := h.2.2.1
theorem inAtom_lt {q s : ℕ} (h : InAtom l q s) : s < l.length := h.2.2.1

theorem digOf_not_marker {m d : ℕ} (h : DigOf l m d) : (kk l d).IsMarker = false :=
  h.2.2.2 d h.2.1 le_rfl

/-- The marker owning a digit is unique. -/
theorem digOf_unique {m m' d : ℕ} (h : DigOf l m d) (h' : DigOf l m' d) : m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · have := h.2.2.2 m' hlt (le_of_lt h'.2.1)
    rw [h'.1] at this; exact absurd this (by decide)
  · exact heq
  · have := h'.2.2.2 m hgt (le_of_lt h.2.1)
    rw [h.1] at this; exact absurd this (by decide)

theorem inRule_unique {r r' o : ℕ} (h : InRule l r o) (h' : InRule l r' o) : r = r' := by
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · have := h.2.2.2 r' hlt (le_of_lt h'.2.1)
    rw [h'.1] at this; exact absurd this (by decide)
  · exact heq
  · have := h'.2.2.2 r hgt (le_of_lt h.2.1)
    rw [h.1] at this; exact absurd this (by decide)

theorem inAtom_unique {q q' s : ℕ} (h : InAtom l q s) (h' : InAtom l q' s) : q = q' := by
  have hA : ∀ κ, isAtomK κ = true → isAtomEndK κ = true := by decide
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · have := h.2.2.2 q' hlt (le_of_lt h'.2.1)
    rw [hA _ h'.1] at this; exact absurd this (by decide)
  · exact heq
  · have := h'.2.2.2 q hgt (le_of_lt h.2.1)
    rw [hA _ h.1] at this; exact absurd this (by decide)

theorem item_unique {p m m' : ℕ} (h : Item l p m) (h' : Item l p m') : m = m' := by
  rcases h with h | ⟨hk, h⟩ | ⟨hk, hm, h⟩ <;> rcases h' with h' | ⟨hk', h'⟩ | ⟨hk', hm', h'⟩
  · exact digOf_unique h h'
  · have := digOf_not_marker h; rw [hk'] at this; exact absurd this (by decide)
  · have := digOf_not_marker h; rw [hk'] at this; exact absurd this (by decide)
  · have := digOf_not_marker h'; rw [hk] at this; exact absurd this (by decide)
  · exact inRule_unique h h'
  · rw [hk] at hk'; exact absurd hk' (by decide)
  · have := digOf_not_marker h'; rw [hk] at this; exact absurd this (by decide)
  · rw [hk] at hk'; exact absurd hk' (by decide)
  · exact inAtom_unique h h'

theorem item_lt {p m : ℕ} (h : Item l p m) : p < l.length ∧ m < l.length := by
  rcases h with h | ⟨-, h⟩ | ⟨-, -, h⟩
  · exact ⟨h.2.2.1, by have := h.2.1; have := h.2.2.1; omega⟩
  · exact ⟨h.2.2.1, by have := h.2.1; have := h.2.2.1; omega⟩
  · exact ⟨h.2.2.1, by have := h.2.1; have := h.2.2.1; omega⟩

theorem isItem_lt {p : ℕ} (h : IsItem l p) : p < l.length := by
  obtain ⟨m, -, hm⟩ := h; exact (item_lt hm).1

/-! ### Sibling lists and the index correspondence -/

/-- `L` lists, in increasing order, a complete class of siblings. -/
structure SibList (l : List Token) (L : List ℕ) : Prop where
  ne : L ≠ []
  sorted : L.Pairwise (· < ·)
  item : ∀ p ∈ L, IsItem l p
  sib : ∀ p ∈ L, ∀ p', Sib l p' p ↔ p' ∈ L

theorem SibList.first_iff {L : List ℕ} (hL : SibList l L) {p : ℕ} (hp : p ∈ L) :
    FirstI l p ↔ p = L.head hL.ne := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hL.ne
  have hs := hL.sorted
  rw [List.pairwise_cons] at hs
  constructor
  · rintro ⟨-, h⟩
    simp only [List.head_cons]
    rcases List.mem_cons.mp hp with h' | h'
    · exact h'
    · exact absurd (hs.1 p h') (h x (isItem_lt (hL.item x List.mem_cons_self))
        ((hL.sib p hp x).mpr (List.mem_cons_self)))
  · rintro rfl
    refine ⟨hL.item _ hp, fun p' _ hp' hlt => ?_⟩
    rcases List.mem_cons.mp ((hL.sib _ hp p').mp hp') with h' | h'
    · simp [h'] at hlt
    · have := hs.1 p' h'
      have hlt' : p' < p := hlt
      omega

theorem SibList.prev_iff {L : List ℕ} (hL : SibList l L) (i : ℕ) (hi : i + 1 < L.length) (p' : ℕ) :
    PrevI l p' (L[i + 1]) ↔ p' = L[i] := by
  have hs := List.pairwise_iff_getElem.mp hL.sorted
  have hmem : L[i + 1] ∈ L := List.getElem_mem _
  constructor
  · rintro ⟨hsib, hlt, hbetween⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hL.sib _ hmem p').mp hsib)
    have hji : j < i + 1 := by
      by_contra h
      rcases Nat.lt_or_ge (i + 1) j with h' | h'
      · exact absurd (hs _ _ hi hj h') (by omega)
      · have : j = i + 1 := by omega
        subst this; omega
    rcases Nat.lt_or_ge j i with h' | h'
    · exfalso
      exact hbetween (L[i]) (isItem_lt (hL.item _ (List.getElem_mem _)))
        ((hL.sib _ hmem _).mpr (List.getElem_mem _))
        ⟨hs _ _ hj (by omega) h', hs _ _ (by omega) hi (by omega)⟩
    · have : j = i := by omega
      subst this; rfl
  · rintro rfl
    refine ⟨(hL.sib _ hmem _).mpr (List.getElem_mem _), hs _ _ (by omega) hi (by omega),
      fun z _ hz ⟨h1, h2⟩ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hL.sib _ hmem z).mp hz)
    have h1' : i < j := by
      by_contra h
      rcases Nat.lt_or_ge j i with h' | h'
      · exact absurd (hs _ _ hj (by omega) h') (by omega)
      · have : j = i := by omega
        subst this; omega
    have h2' : j < i + 1 := by
      by_contra h
      rcases Nat.lt_or_ge (i + 1) j with h' | h'
      · exact absurd (hs _ _ hi hj h') (by omega)
      · have : j = i + 1 := by omega
        subst this; omega
    omega

theorem SibList.no_prev_head {L : List ℕ} (hL : SibList l L) (p' : ℕ) :
    ¬ PrevI l p' (L[0]'(List.length_pos_of_ne_nil hL.ne)) := by
  rintro ⟨hsib, hlt, -⟩
  have hmem : L[0]'(List.length_pos_of_ne_nil hL.ne) ∈ L := List.getElem_mem _
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hL.sib _ hmem p').mp hsib)
  have hs := List.pairwise_iff_getElem.mp hL.sorted
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; omega
  · exact absurd (hs _ _ _ hj h) (by omega)

/-- **The index correspondence**: on two complete sibling classes, `D` relates exactly the
items with the same index. -/
theorem dok_get {D : ℕ → ℕ → Prop} (hD : DOK l D) {L1 L2 : List ℕ} (h1 : SibList l L1)
    (h2 : SibList l L2) : ∀ (i j : ℕ) (hi : i < L1.length) (hj : j < L2.length),
      D (L1[i]) (L2[j]) ↔ i = j := by
  intro i
  induction i with
  | zero =>
    intro j hi hj
    rw [hD _ (isItem_lt (h1.item _ (List.getElem_mem _))) _
      (isItem_lt (h2.item _ (List.getElem_mem _)))]
    have hf1 : FirstI l (L1[0]) := (h1.first_iff (List.getElem_mem _)).mpr (by
      simp [List.head_eq_getElem])
    simp only [h1.item _ (List.getElem_mem _), h2.item _ (List.getElem_mem _), true_and, hf1]
    constructor
    · rintro (h | ⟨p', -, q', -, hp', -, -⟩)
      · have := (h2.first_iff (List.getElem_mem _)).mp h
        rw [List.head_eq_getElem] at this
        have hs := List.pairwise_iff_getElem.mp h2.sorted
        by_contra hne
        exact absurd (hs 0 j (List.length_pos_of_ne_nil h2.ne) hj (by omega)) (by omega)
      · exact absurd hp' (h1.no_prev_head p')
    · intro h
      subst h
      exact Or.inl ((h2.first_iff (List.getElem_mem _)).mpr (by simp [List.head_eq_getElem]))
  | succ i ih =>
    intro j hj1 hj2
    rw [hD _ (isItem_lt (h1.item _ (List.getElem_mem _))) _
      (isItem_lt (h2.item _ (List.getElem_mem _)))]
    simp only [h1.item _ (List.getElem_mem _), h2.item _ (List.getElem_mem _), true_and]
    have hnf : ¬ FirstI l (L1[i + 1]) := by
      rw [h1.first_iff (List.getElem_mem _), List.head_eq_getElem]
      have hs := List.pairwise_iff_getElem.mp h1.sorted
      intro h
      exact absurd (hs 0 (i + 1) (by omega) hj1 (by omega)) (by omega)
    simp only [hnf, false_and, false_or]
    constructor
    · rintro ⟨p', -, q', -, hp', hq', hd⟩
      rw [h1.prev_iff i hj1] at hp'
      subst hp'
      rcases j with _ | j
      · exact absurd hq' (h2.no_prev_head q')
      · rw [h2.prev_iff j hj2] at hq'
        subst hq'
        rw [ih j (by omega) (by omega)] at hd
        omega
    · intro h
      subst h
      exact ⟨L1[i], isItem_lt (h1.item _ (List.getElem_mem _)), L2[i],
        isItem_lt (h2.item _ (List.getElem_mem _)), (h1.prev_iff i hj1 _).mpr rfl,
        (h2.prev_iff i hj2 _).mpr rfl, (ih i (by omega) (by omega)).mpr rfl⟩

end FCD
