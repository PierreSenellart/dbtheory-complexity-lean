import Proof.Sem1

/-!
# Boundaries, distances and factors of the word
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- The letter markers. -/
def letters (l : List Token) : List ℕ := posIn (· == .letter) l 0 l.length

/-- The boundaries of factors: the letter markers, then the end (position `0`). -/
def bnds (l : List Token) : List ℕ := letters l ++ [0]

/-- The word. -/
def wordL (l : List Token) : List ℕ := (letters l).map (nameAt l)

/-- The factor of the word between boundary indices `i` and `j`. -/
def wf (l : List Token) (i j : ℕ) : List ℕ := ((wordL l).drop i).take (j - i)

theorem kd_letter_iff {x : ℕ} : kd l .letter x ↔ x ∈ letters l := by
  rw [letters, mem_posIn, kd]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨Nat.zero_le _, h1, by rw [h2]; rfl⟩
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, by simpa using h2⟩

theorem letters_sorted : (letters l).Pairwise (· < ·) := posIn_sorted _ _ _

theorem letters_lt {x : ℕ} (h : x ∈ letters l) : x < l.length := (mem_posIn.mp h).2.1

theorem length_bnds : (bnds l).length = (letters l).length + 1 := by simp [bnds]

theorem bnds_get_lt {k : ℕ} (hk : k < (letters l).length) :
    (bnds l)[k]'(by rw [length_bnds]; omega) = (letters l)[k] := by
  simp [bnds, List.getElem_append_left hk]

theorem bnds_get_last : (bnds l)[(letters l).length]'(by rw [length_bnds]; omega) = 0 := by
  simp [bnds]

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

omit hg in
theorem isEnd_iff {x : ℕ} : IsEnd l x ↔ x = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    exact h2 0 hn (by omega)
  · rintro rfl
    exact ⟨hn, fun y _ h => by omega⟩

theorem letters_pos {x : ℕ} (h : x ∈ letters l) : 0 < x := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0
    have := (mem_posIn.mp h).2.2
    rw [g_first hg hn] at this; exact absurd this (by decide)
  · exact h0

theorem bd_iff {x : ℕ} : Bd l x ↔ x ∈ bnds l := by
  rw [Bd, kd_letter_iff, isEnd_iff hn, bnds, List.mem_append, List.mem_singleton]

theorem bnds_nodup : (bnds l).Nodup := by
  rw [bnds, List.nodup_append]
  refine ⟨posIn_nodup _ _ _, List.nodup_singleton _, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  exact Nat.ne_of_gt (letters_pos hg hn ha)

omit hg hn in
theorem bnds_letter {k : ℕ} (hk : k < (letters l).length) : kd l .letter ((letters l)[k]) :=
  kd_letter_iff.mpr (List.getElem_mem _)

theorem bnds_not_letter_last : ¬ kd l .letter 0 := by
  intro h
  have := letters_pos hg hn (kd_letter_iff.mp h)
  omega

/-- Boundary indices: every boundary is `bnds[i]` for a unique `i`. -/
theorem bd_get {x : ℕ} (h : Bd l x) : ∃ i, ∃ hi : i < (bnds l).length, x = (bnds l)[i] := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((bd_iff hg hn).mp h)
  exact ⟨i, hi, he.symm⟩

theorem bnds_get_inj {i j : ℕ} (hi : i < (bnds l).length) (hj : j < (bnds l).length)
    (h : (bnds l)[i] = (bnds l)[j]) : i = j :=
  (List.Nodup.getElem_inj_iff (bnds_nodup hg hn)).mp h

theorem bnds_cases {i : ℕ} (hi : i < (bnds l).length) :
    (∃ h : i < (letters l).length, (bnds l)[i] = (letters l)[i]) ∨
      (i = (letters l).length ∧ (bnds l)[i] = 0) := by
  have hi' := hi
  rw [length_bnds] at hi'
  rcases Nat.lt_or_ge i (letters l).length with h | h
  · exact Or.inl ⟨h, bnds_get_lt h⟩
  · have : i = (letters l).length := by omega
    subst this
    exact Or.inr ⟨rfl, bnds_get_last⟩

omit hg hn in
theorem letters_lt_iff {i j : ℕ} (hi : i < (letters l).length) (hj : j < (letters l).length) :
    (letters l)[i] < (letters l)[j] ↔ i < j := by
  have hs := List.pairwise_iff_getElem.mp (letters_sorted (l := l))
  constructor
  · intro h
    by_contra h'
    rcases Nat.lt_or_ge j i with h'' | h''
    · exact absurd (hs _ _ hj hi h'') (by omega)
    · have : i = j := by omega
      subst this; omega
  · intro h; exact hs _ _ hi hj h

theorem kd_letter_get {i : ℕ} (hi : i < (bnds l).length) :
    kd l .letter ((bnds l)[i]) ↔ i < (letters l).length := by
  rcases bnds_cases hg hn hi with ⟨h, he⟩ | ⟨h, he⟩
  · rw [he]; exact ⟨fun _ => h, fun _ => bnds_letter h⟩
  · rw [he]; exact ⟨fun h' => absurd h' (bnds_not_letter_last hg hn), fun h' => by omega⟩

theorem isEnd_get {i : ℕ} (hi : i < (bnds l).length) :
    IsEnd l ((bnds l)[i]) ↔ i = (letters l).length := by
  rw [isEnd_iff hn]
  rcases bnds_cases hg hn hi with ⟨h, he⟩ | ⟨h, he⟩
  · rw [he]
    have := letters_pos hg hn (List.getElem_mem (l := letters l) h)
    constructor
    · intro h'; omega
    · intro h'; omega
  · rw [he]; exact ⟨fun _ => h, fun _ => rfl⟩

theorem bLt_get {i j : ℕ} (hi : i < (bnds l).length) (hj : j < (bnds l).length) :
    BLt l ((bnds l)[i]) ((bnds l)[j]) ↔ i < j := by
  rw [BLt, kd_letter_get hg hn hi, kd_letter_get hg hn hj, isEnd_get hg hn hj]
  rw [length_bnds] at hi hj
  constructor
  · rintro ⟨h1, (⟨h2, h3⟩ | h2)⟩
    · rw [bnds_get_lt h1, bnds_get_lt h2, letters_lt_iff h1 h2] at h3; exact h3
    · omega
  · intro h
    refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge j (letters l).length with h' | h'
    · left
      refine ⟨h', ?_⟩
      rw [bnds_get_lt (by omega : i < _), bnds_get_lt h', letters_lt_iff (by omega) h']
      exact h
    · right; omega

theorem bLe_get {i j : ℕ} (hi : i < (bnds l).length) (hj : j < (bnds l).length) :
    BLe l ((bnds l)[i]) ((bnds l)[j]) ↔ i ≤ j := by
  rw [BLe, bLt_get hg hn hi hj, bd_iff hg hn]
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact le_of_eq (bnds_get_inj hg hn hi hj h)
    · exact le_of_lt h
  · intro h
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'; exact Or.inl ⟨List.getElem_mem _, rfl⟩
    · exact Or.inr h'

omit hg hn in
theorem bd_of_bLe {b x : ℕ} (h : BLe l b x) : Bd l b ∧ Bd l x := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, (⟨h2, -⟩ | h2)⟩
  · exact ⟨h1, h1⟩
  · exact ⟨Or.inl h1, Or.inl h2⟩
  · exact ⟨Or.inl h1, Or.inr h2⟩

omit hg hn in
theorem bd_of_bLt {b x : ℕ} (h : BLt l b x) : Bd l b ∧ Bd l x := bd_of_bLe (Or.inr h)

omit hg hn in
theorem bSucc_bd {b x : ℕ} (h : BSucc l b x) : Bd l b ∧ Bd l x := by
  rcases h with ⟨h1, (⟨h2, -⟩ | ⟨h2, -⟩)⟩
  · exact ⟨Or.inl h1, Or.inl h2⟩
  · exact ⟨Or.inl h1, Or.inr h2⟩

theorem bSucc_get {i j : ℕ} (hi : i < (bnds l).length) (hj : j < (bnds l).length) :
    BSucc l ((bnds l)[i]) ((bnds l)[j]) ↔ j = i + 1 := by
  have hbl := (length_bnds (l := l))
  constructor
  · rintro ⟨h1, (⟨h2, h3, h4⟩ | ⟨h2, h4⟩)⟩
    · rw [kd_letter_get hg hn] at h1 h2
      rw [bnds_get_lt h1, bnds_get_lt h2, letters_lt_iff h1 h2] at h3
      by_contra hne
      have hk : i + 1 < (letters l).length := by omega
      apply h4 _ (letters_lt (List.getElem_mem hk)) (bnds_letter hk)
      rw [bnds_get_lt h1, bnds_get_lt h2, letters_lt_iff h1 hk,
        letters_lt_iff hk h2]
      omega
    · rw [kd_letter_get hg hn] at h1
      rw [isEnd_get hg hn] at h2
      by_contra hne
      have hk : i + 1 < (letters l).length := by omega
      apply h4 _ (letters_lt (List.getElem_mem hk)) (bnds_letter hk)
      rw [bnds_get_lt h1, letters_lt_iff h1 hk]
      omega
  · rintro rfl
    have h1 : i < (letters l).length := by omega
    refine ⟨(kd_letter_get hg hn hi).mpr h1, ?_⟩
    rcases Nat.lt_or_ge (i + 1) (letters l).length with h2 | h2
    · left
      refine ⟨(kd_letter_get hg hn hj).mpr h2, ?_, ?_⟩
      · rw [bnds_get_lt h1, bnds_get_lt h2, letters_lt_iff h1 h2]; omega
      · intro z hz hzl ⟨hz1, hz2⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (kd_letter_iff.mp hzl)
        rw [bnds_get_lt h1, letters_lt_iff h1 hk] at hz1
        rw [bnds_get_lt h2, letters_lt_iff hk h2] at hz2
        omega
    · right
      refine ⟨(isEnd_get hg hn hj).mpr (by omega), ?_⟩
      intro z hz hzl hz1
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (kd_letter_iff.mp hzl)
      rw [bnds_get_lt h1, letters_lt_iff h1 hk] at hz1
      omega

theorem firstB_get {i : ℕ} (hi : i < (bnds l).length) : FirstB l ((bnds l)[i]) ↔ i = 0 := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [kd_letter_get hg hn hi] at h1
      rcases Nat.eq_zero_or_pos i with h | h
      · exact h
      · exfalso
        apply h2 _ (letters_lt (List.getElem_mem (by omega : 0 < (letters l).length)))
          (bnds_letter (by omega))
        rw [bnds_get_lt h1, letters_lt_iff (by omega) h1]; exact h
    · rw [isEnd_get hg hn hi] at h1
      have : (letters l).length = 0 := by
        by_contra h
        exact h2 _ (letters_lt (List.getElem_mem (by omega : 0 < (letters l).length)))
          (bnds_letter (by omega))
      omega
  · rintro rfl
    rcases Nat.eq_zero_or_pos (letters l).length with h | h
    · right
      refine ⟨(isEnd_get hg hn _).mpr h.symm, fun z _ hz => ?_⟩
      have := kd_letter_iff.mp hz
      rw [List.length_eq_zero_iff] at h; rw [h] at this; simp at this
    · left
      refine ⟨(kd_letter_get hg hn _).mpr h, fun z _ hz hlt => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (kd_letter_iff.mp hz)
      rw [bnds_get_lt h, letters_lt_iff hk h] at hlt
      omega

theorem bnds_lt {m : ℕ} (hm : m < (bnds l).length) : (bnds l)[m] < l.length := by
  have := (bd_iff hg hn).mpr (List.getElem_mem hm)
  rcases this with h | h
  · exact h.1
  · exact h.1

/-- **The distance relation**: once `E` satisfies its defining property, it relates
`(bnds[i], bnds[i'])` and `(bnds[j], bnds[j'])` exactly when the two factors have the same
length. -/
theorem eok_get {E : ℕ → ℕ → ℕ → ℕ → Prop} (hE : EOK l E) {i j j' : ℕ}
    (hi : i < (bnds l).length) (hj : j < (bnds l).length) :
    ∀ (k : ℕ) (hk : k < (bnds l).length) (hj' : j' < (bnds l).length),
      E ((bnds l)[i]) ((bnds l)[k]) ((bnds l)[j]) ((bnds l)[j']) ↔
        i ≤ k ∧ j ≤ j' ∧ k - i = j' - j := by
  have hlt : ∀ m (hm : m < (bnds l).length), (bnds l)[m] < l.length := fun m hm =>
    bnds_lt hg hn hm
  intro k
  induction k generalizing j' with
  | zero =>
    intro hk hj'
    rw [hE _ (hlt _ hi) _ (hlt _ hk) _ (hlt _ hj) _ (hlt _ hj')]
    simp only [(bd_iff hg hn).mpr (List.getElem_mem hi), (bd_iff hg hn).mpr (List.getElem_mem hj),
      true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨x', -, y', -, h1, -, -⟩)
      · have := bnds_get_inj hg hn hk hi h1
        have := bnds_get_inj hg hn hj' hj h2
        omega
      · obtain ⟨m, hm, rfl⟩ := bd_get hg hn (bSucc_bd h1).1
        rw [bSucc_get hg hn hm hk] at h1; omega
    · rintro ⟨h1, h2, h3⟩
      left
      have : i = 0 := by omega
      subst this
      have : j' = j := by omega
      subst this
      exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk hj'
    rw [hE _ (hlt _ hi) _ (hlt _ hk) _ (hlt _ hj) _ (hlt _ hj')]
    simp only [(bd_iff hg hn).mpr (List.getElem_mem hi), (bd_iff hg hn).mpr (List.getElem_mem hj),
      true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨x', -, y', -, h1, h2, h3⟩)
      · have := bnds_get_inj hg hn hk hi h1
        have := bnds_get_inj hg hn hj' hj h2
        omega
      · obtain ⟨m, hm, rfl⟩ := bd_get hg hn (bSucc_bd h1).1
        obtain ⟨m', hm', rfl⟩ := bd_get hg hn (bSucc_bd h2).1
        rw [bSucc_get hg hn hm hk] at h1
        rw [bSucc_get hg hn hm' hj'] at h2
        have hmk : m = k := by omega
        subst hmk
        rw [ih hm hm'] at h3
        omega
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · left
        subst h
        have : j' = j := by omega
        subst this
        exact ⟨rfl, rfl⟩
      · right
        refine ⟨_, hlt k (by omega), _, hlt (j' - 1) (by omega), (bSucc_get hg hn _ _).mpr rfl,
          (bSucc_get hg hn (by omega) hj').mpr (by omega), ?_⟩
        rw [ih (by omega) (by omega)]
        omega

theorem eok_bd {E : ℕ → ℕ → ℕ → ℕ → Prop} (hE : EOK l E) {b x c y : ℕ} (hb : b < l.length)
    (hx : x < l.length) (hc : c < l.length) (hy : y < l.length) (h : E b x c y) :
    Bd l b ∧ Bd l x ∧ Bd l c ∧ Bd l y := by
  rw [hE b hb x hx c hc y hy] at h
  obtain ⟨h1, h2, (⟨rfl, rfl⟩ | ⟨x', -, y', -, h3, h4, -⟩)⟩ := h
  · exact ⟨h1, h1, h2, h2⟩
  · exact ⟨h1, (bSucc_bd h3).2, h2, (bSucc_bd h4).2⟩

omit hg hn in
theorem wf_eq_iff {i i' j j' : ℕ} (hii : i ≤ i') (hi' : i' ≤ (letters l).length) (hjj : j ≤ j')
    (hj' : j' ≤ (letters l).length) :
    wf l i i' = wf l j j' ↔ i' - i = j' - j ∧
      ∀ t (ht : t < i' - i), (wordL l)[i + t]? = (wordL l)[j + t]? := by
  have hw : (wordL l).length = (letters l).length := by simp [wordL]
  unfold wf
  constructor
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_take, List.length_drop, hw] at hlen
    refine ⟨by omega, fun t ht => ?_⟩
    have := congrArg (fun L => L[t]?) h
    simp only [List.getElem?_take, List.getElem?_drop] at this
    rw [if_pos ht, if_pos (by omega)] at this
    exact this
  · rintro ⟨h1, h2⟩
    apply List.ext_getElem?
    intro t
    simp only [List.getElem?_take, List.getElem?_drop]
    rw [h1]
    split
    · rename_i ht; exact h2 t (by omega)
    · rfl

omit hg hn in
theorem wordL_get {k : ℕ} (hk : k < (letters l).length) :
    (wordL l)[k]? = some (nameAt l ((letters l)[k])) := by
  simp [wordL, hk]

/-- **Word equality of factors.** -/
theorem wordEq_get {D : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop} (hD : DOK l D) (hE : EOK l E)
    {i i' j j' : ℕ} (hi : i' < (bnds l).length) (hj : j' < (bnds l).length) (hii : i ≤ i')
    (hjj : j ≤ j') :
    WordEq l D E ((bnds l)[i]) ((bnds l)[i']) ((bnds l)[j]) ((bnds l)[j']) ↔
      wf l i i' = wf l j j' := by
  have hbl := length_bnds (l := l)
  rw [wf_eq_iff hii (by omega) hjj (by omega), WordEq,
    eok_get hg hn hE (by omega) (by omega) _ hi hj]
  constructor
  · rintro ⟨⟨-, -, h1⟩, h2⟩
    refine ⟨h1, fun t ht => ?_⟩
    have hx := bnds_lt hg hn (show i + t < (bnds l).length by omega)
    have hy := bnds_lt hg hn (show j + t < (bnds l).length by omega)
    obtain ⟨hly, hne⟩ := h2 _ hx _ hy ((bLe_get hg hn (by omega) (by omega)).mpr (by omega))
      ((bLt_get hg hn (by omega) hi).mpr (by omega))
      ((eok_get hg hn hE (by omega) (by omega) _ (by omega) (by omega)).mpr (by omega))
    have hk1 : i + t < (letters l).length := by omega
    have hk2 : j + t < (letters l).length := by omega
    rw [bnds_get_lt hk1, bnds_get_lt hk2] at hne
    rw [nameEq_iff hD (by have := (kd_letter_iff.mpr (List.getElem_mem hk1)).2; rw [this]; rfl)
      (by have := (kd_letter_iff.mpr (List.getElem_mem hk2)).2; rw [this]; rfl)] at hne
    rw [wordL_get hk1, wordL_get hk2, hne]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hii, hjj, h1⟩, fun x hx y hy hbx hxb hE' => ?_⟩
    obtain ⟨k, hk, rfl⟩ := bd_get hg hn (bd_of_bLe hbx).2
    obtain ⟨m, hm, rfl⟩ := bd_get hg hn (eok_bd hg hn hE (bnds_lt hg hn (by omega)) hx
      (bnds_lt hg hn (by omega)) hy hE').2.2.2
    rw [bLe_get hg hn (by omega) hk] at hbx
    rw [bLt_get hg hn hk hi] at hxb
    rw [eok_get hg hn hE (by omega) (by omega) _ hk hm] at hE'
    have hk1 : k < (letters l).length := by omega
    have hm1 : m < (letters l).length := by omega
    refine ⟨(kd_letter_get hg hn hm).mpr hm1, ?_⟩
    rw [bnds_get_lt hk1, bnds_get_lt hm1]
    rw [nameEq_iff hD (by have := (kd_letter_iff.mpr (List.getElem_mem hk1)).2; rw [this]; rfl)
      (by have := (kd_letter_iff.mpr (List.getElem_mem hm1)).2; rw [this]; rfl)]
    have := h2 (k - i) (by omega)
    rw [show i + (k - i) = k by omega, show j + (k - i) = m by omega, wordL_get hk1,
      wordL_get hm1] at this
    exact Option.some_injective _ this

end WithGrammar

end FCD
