import Proof.WordPos

/-!
# Positional semantics for the membership proof

Values of numbers bit by bit, and the relations giving the index of a position
within its segment (the offset of a digit in its number, the index of a number
in its list), characterized by a first-order recursion.
-/

open Problem

namespace PF

namespace MP

/-! ### Bits of binary numbers -/

theorem testBit_ofDigits : ∀ (l : List ℕ), (∀ d ∈ l, d < 2) → ∀ k,
    (Nat.ofDigits 2 l).testBit k = (l.getD k 0 == 1) := by
  intro l
  induction l with
  | nil => intro _ k; simp
  | cons a l ih =>
    intro hl k
    have ha : a < 2 := hl a (by simp)
    have hl' : ∀ d ∈ l, d < 2 := fun d hd => hl d (by simp [hd])
    rw [Nat.ofDigits_cons]
    cases k with
    | zero =>
      rw [Nat.testBit_zero]
      interval_cases a <;> simp [Nat.add_mul_mod_self_left]
    | succ k =>
      rw [Nat.testBit_succ, show (a + 2 * Nat.ofDigits 2 l) / 2 = Nat.ofDigits 2 l by omega, ih hl' k]
      simp

theorem ofDigits_eq_iff {l l' : List ℕ} (hl : ∀ d ∈ l, d < 2) (hl' : ∀ d ∈ l', d < 2) :
    Nat.ofDigits 2 l = Nat.ofDigits 2 l' ↔ ∀ k, (l.getD k 0 = 1 ↔ l'.getD k 0 = 1) := by
  constructor
  · intro h k
    have := congrArg (fun n => n.testBit k) h
    simp only [testBit_ofDigits l hl, testBit_ofDigits l' hl'] at this
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_ofDigits l hl, testBit_ofDigits l' hl']
    have := h k
    by_cases h1 : l.getD k 0 = 1 <;> simp_all

/-! ### Positions in sorted lists -/

theorem getElem?_sorted {α : Type*} [LinearOrder α] :
    ∀ (L : List α), L.Pairwise (· < ·) → ∀ (x : α), x ∈ L → ∀ k,
      L[k]? = some x ↔ (L.filter fun y => decide (y < x)).length = k := by
  intro L
  induction L with
  | nil => intro _ x hx; simp at hx
  | cons a L ih =>
    intro hL x hx k
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.mp hx with rfl | hx'
    · have : (L.filter fun y => decide (y < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy; simp [le_of_lt (hL.1 y hy)]
      rw [List.filter_cons_of_neg (by simp), this]
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.getElem?_cons_succ, List.length_nil]
        constructor
        · intro h
          have := List.mem_of_getElem? h
          exact absurd (hL.1 x this) (lt_irrefl x)
        · intro h; omega
    · have hax : a < x := hL.1 x hx'
      rw [List.filter_cons_of_pos (by simpa using hax), List.length_cons]
      cases k with
      | zero => simp; exact ne_of_lt hax
      | succ k => simp only [List.getElem?_cons_succ, ih hL.2 x hx' k]; omega

/-! ### Index relations -/

section Index

variable {n : ℕ} (E B : Fin n → Prop)

open Classical in
/-- The elements of the segment of `i` before `i`. -/
noncomputable def befG (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i' => i' < i ∧ E i' ∧ ∀ j, i' ≤ j → j < i → ¬ B j

/-- The index of a position among the elements of its segment. -/
noncomputable def idxG (i : Fin n) : ℕ := (befG E B i).card

/-- `i'` is the element just before `i` in its segment. -/
def prevG (i' i : Fin n) : Prop :=
  E i' ∧ i' < i ∧ (∀ j, i' ≤ j → j < i → ¬ B j) ∧ ∀ m, i' < m → m < i → ¬ E m

/-- The recursive characterization of the index relation. -/
def IdxStep (R : Fin n → Fin n → Prop) (i k : Fin n) : Prop :=
  E i ∧ (((¬ ∃ i', prevG E B i' i) ∧ (k : ℕ) = 0) ∨
    ∃ i' k', prevG E B i' i ∧ R i' k' ∧ (k : ℕ) = k' + 1)

theorem mem_befG {i x : Fin n} : x ∈ befG E B i ↔ x < i ∧ E x ∧ ∀ j, x ≤ j → j < i → ¬ B j := by
  classical
  simp [befG]

theorem idxG_lt (i : Fin n) : idxG E B i < n := by
  classical
  have h1 : befG E B i ⊆ Finset.Iio i := fun x hx => by
    rw [mem_befG] at hx; simpa using hx.1
  calc idxG E B i ≤ (Finset.Iio i).card := Finset.card_le_card h1
    _ = i := Fin.card_Iio i
    _ < n := i.2

theorem idxG_prev {i' i : Fin n} (h : prevG E B i' i) :
    idxG E B i = idxG E B i' + 1 := by
  classical
  obtain ⟨hE', hlt, hnb, hnE⟩ := h
  have hset : befG E B i = insert i' (befG E B i') := by
    ext x
    rw [Finset.mem_insert, mem_befG, mem_befG]
    constructor
    · rintro ⟨hx, hEx, hb⟩
      rcases lt_trichotomy x i' with h | rfl | h
      · exact Or.inr ⟨h, hEx, fun j h1 h2 => hb j h1 (lt_trans h2 hlt)⟩
      · exact Or.inl rfl
      · exact absurd hEx (hnE x h hx)
    · rintro (rfl | ⟨hx, hEx, hb⟩)
      · exact ⟨hlt, hE', hnb⟩
      · refine ⟨lt_trans hx hlt, hEx, fun j h1 h2 => ?_⟩
        by_cases hj : j < i'
        · exact hb j h1 hj
        · exact hnb j (not_lt.mp hj) h2
  unfold idxG
  rw [hset, Finset.card_insert_of_notMem]
  rw [mem_befG]; exact fun h => lt_irrefl _ h.1

theorem idxG_first {i : Fin n} (h : ¬ ∃ i', prevG E B i' i) : idxG E B i = 0 := by
  classical
  unfold idxG
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  apply h
  have hne : (befG E B i).Nonempty := ⟨x, hx⟩
  refine ⟨(befG E B i).max' hne, ?_⟩
  have hm := Finset.max'_mem _ hne
  rw [mem_befG] at hm
  refine ⟨hm.2.1, hm.1, hm.2.2, fun m hm1 hm2 hEm => ?_⟩
  have : m ∈ befG E B i := by
    rw [mem_befG]
    exact ⟨hm2, hEm, fun j h1 h2 => hm.2.2 j (le_of_lt (lt_of_lt_of_le hm1 h1)) h2⟩
  exact absurd ((befG E B i).le_max' m this) (not_le.mpr hm1)

/-- **The index relation is the unique solution of its recursion.** -/
theorem idx_char (R : Fin n → Fin n → Prop) :
    (∀ i k, R i k ↔ IdxStep E B R i k) ↔ ∀ i k, R i k ↔ E i ∧ (k : ℕ) = idxG E B i := by
  constructor
  · intro hR i
    induction' hi : (i : ℕ) using Nat.strong_induction_on with m ih generalizing i
    intro k
    rw [hR i k]
    unfold IdxStep
    refine and_congr_right fun _ => ?_
    by_cases hp : ∃ i', prevG E B i' i
    · obtain ⟨i', hi'⟩ := hp
      rw [idxG_prev E B hi']
      have hlt : (i' : ℕ) < m := hi ▸ hi'.2.1
      constructor
      · rintro (⟨hn, -⟩ | ⟨i'', k', hp'', hR', hk⟩)
        · exact absurd ⟨i', hi'⟩ hn
        · -- the predecessor is unique
          have heq : i'' = i' := by
            rcases lt_trichotomy i'' i' with h | h | h
            · exact absurd hi'.1 (hp''.2.2.2 i' h hi'.2.1)
            · exact h
            · exact absurd hp''.1 (hi'.2.2.2 i'' h hp''.2.1)
          subst heq
          rw [ih _ (hi ▸ hp''.2.1) i'' rfl k'] at hR'
          omega
      · intro hk
        refine Or.inr ⟨i', ⟨idxG E B i', idxG_lt E B i'⟩, hi', ?_, by simp [hk]⟩
        rw [ih _ hlt i' rfl]
        exact ⟨hi'.1, rfl⟩
    · rw [idxG_first E B hp]
      constructor
      · rintro (⟨-, hk⟩ | ⟨i', -, hp', -⟩)
        · exact hk
        · exact absurd ⟨i', hp'⟩ hp
      · intro hk; exact Or.inl ⟨hp, hk⟩
  · intro hR i k
    rw [hR i k]
    unfold IdxStep
    refine and_congr_right fun _ => ?_
    by_cases hp : ∃ i', prevG E B i' i
    · obtain ⟨i', hi'⟩ := hp
      rw [idxG_prev E B hi']
      constructor
      · intro hk
        refine Or.inr ⟨i', ⟨idxG E B i', idxG_lt E B i'⟩, hi', (hR _ _).mpr ⟨hi'.1, rfl⟩, by simp [hk]⟩
      · rintro (⟨hn, -⟩ | ⟨i'', k', hp'', hR', hk⟩)
        · exact absurd ⟨i', hi'⟩ hn
        · have heq : i'' = i' := by
            rcases lt_trichotomy i'' i' with h | h | h
            · exact absurd hi'.1 (hp''.2.2.2 i' h hi'.2.1)
            · exact h
            · exact absurd hp''.1 (hi'.2.2.2 i'' h hp''.2.1)
          subst heq
          rw [hR] at hR'
          omega
    · rw [idxG_first E B hp]
      constructor
      · intro hk; exact Or.inl ⟨hp, hk⟩
      · rintro (⟨-, hk⟩ | ⟨i', -, hp', -⟩)
        · exact hk
        · exact absurd ⟨i', hp'⟩ hp

end Index

/-! ### Offsets of digits, indices of numbers, values -/

section Word

variable (w : List Spec.Tok)

open WPos

/-- The offset of a digit in its number. -/
noncomputable def offset (i : Pos w) : ℕ := idxG (fun i => lv w i = 0) (fun i => lv w i ≠ 0) i

/-- The index of a number in its list. -/
noncomputable def numIdx (p : Pos w) : ℕ := idxG (fun p => IsD w 1 p) (fun j => 2 ≤ lv w j) p

theorem filter_length_eq_card {n : ℕ} (q : Fin n → Prop) [DecidablePred q] :
    ((List.finRange n).filter fun x => decide (q x)).length = (Finset.univ.filter q).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext; simp

theorem digits_getElem (p : Pos w) (k : ℕ) (i : Pos w) :
    (segP w 1 p)[k]? = some i ↔ In w 1 i p ∧ offset w i = k := by
  classical
  have hsorted := pairwise_segP w 1 p
  have hmem : ∀ x, x ∈ segP w 1 p ↔ In w 1 x p := fun x => by simp [segP]
  have hlen : In w 1 i p → ((segP w 1 p).filter fun y => decide (y < i)).length = offset w i := by
    intro hi
    unfold segP offset idxG
    rw [List.filter_filter]
    -- compare the two filters
    have : ∀ x, (decide (x < i) && decide (In w 1 x p)) = decide (x ∈ befG (fun i => lv w i = 0)
        (fun i => lv w i ≠ 0) i) := by
      intro x
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, mem_befG]
      simp only [In, ne_eq, not_not]
      constructor
      · rintro ⟨hxi, -, hx⟩
        exact ⟨hxi, by have := hx x le_rfl (lt_trans hxi hi.1); omega,
          fun j h1 h2 => by have := hx j h1 (lt_trans h2 hi.1); omega⟩
      · rintro ⟨hxi, -, hx⟩
        refine ⟨hxi, lt_trans hxi hi.1, fun j h1 h2 => ?_⟩
        by_cases hj : j < i
        · rw [hx j h1 hj]; omega
        · exact hi.2 j (not_lt.mp hj) h2
    rw [List.filter_congr fun x _ => this x, filter_length_eq_card]
    congr 1; ext; simp
  constructor
  · intro h
    have hi : i ∈ segP w 1 p := List.mem_of_getElem? h
    refine ⟨(hmem i).mp hi, ?_⟩
    rw [getElem?_sorted _ hsorted i hi] at h
    rw [← h, hlen ((hmem i).mp hi)]
  · rintro ⟨hi, hk⟩
    rw [getElem?_sorted _ hsorted i ((hmem i).mpr hi), hlen hi, hk]

theorem nums_getElem (d : Pos w) (k : ℕ) (p : Pos w) :
    (kids w 1 d)[k]? = some p ↔ p ∈ kids w 1 d ∧ numIdx w p = k := by
  classical
  have hsorted : (kids w 1 d).Pairwise (· < ·) := (pairwise_finRange w).filter _
  have hmem : ∀ x, x ∈ kids w 1 d ↔ IsD w 1 x ∧ In w 2 x d := fun x => by simp [kids]
  have hlen : p ∈ kids w 1 d → ((kids w 1 d).filter fun y => decide (y < p)).length = numIdx w p := by
    intro hp
    rw [hmem] at hp
    unfold kids numIdx idxG
    rw [List.filter_filter]
    have : ∀ x, (decide (x < p) && decide (IsD w 1 x ∧ In w (1 + 1) x d)) =
        decide (x ∈ befG (fun p => IsD w 1 p) (fun j => 2 ≤ lv w j) p) := by
      intro x
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, mem_befG]
      simp only [In, not_le]
      constructor
      · rintro ⟨hxp, hD, -, hx⟩
        exact ⟨hxp, hD, fun j h1 h2 => hx j h1 (lt_trans h2 hp.2.1)⟩
      · rintro ⟨hxp, hD, hx⟩
        refine ⟨hxp, hD, lt_trans hxp hp.2.1, fun j h1 h2 => ?_⟩
        by_cases hj : j < p
        · exact hx j h1 hj
        · exact hp.2.2 j (not_lt.mp hj) h2
    rw [List.filter_congr fun x _ => this x, filter_length_eq_card]
    congr 1; ext; simp
  constructor
  · intro h
    have hp : p ∈ kids w 1 d := List.mem_of_getElem? h
    refine ⟨hp, ?_⟩
    rw [getElem?_sorted _ hsorted p hp] at h
    rw [← h, hlen hp]
  · rintro ⟨hp, hk⟩
    rw [getElem?_sorted _ hsorted p hp, hlen hp, hk]

/-- The digits of a number, as Boolean values. -/
noncomputable def digs (p : Pos w) : List ℕ := (segP w 1 p).map fun i => Spec.tokDigit (τ w i)

theorem val_eq_ofDigits (p : Pos w) : val w p = Nat.ofDigits 2 (digs w p) := by
  simp [val, digs, Spec.parseNum, List.map_map, Function.comp_def]

theorem digs_lt (p : Pos w) : ∀ d ∈ digs w p, d < 2 := by
  intro d hd
  simp only [digs, List.mem_map] at hd
  obtain ⟨i, -, rfl⟩ := hd
  unfold Spec.tokDigit; split <;> omega

/-- The bit of offset `k` of a number is one. -/
def Bit (p : Pos w) (k : ℕ) : Prop := ∃ i, In w 1 i p ∧ offset w i = k ∧ τ w i = .digit1

theorem digs_getD (p : Pos w) (k : ℕ) : (digs w p).getD k 0 = 1 ↔ Bit w p k := by
  unfold digs Bit
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases h : (segP w 1 p)[k]? with _ | i
  · simp only [Option.map_none, Option.getD_none, zero_ne_one, false_iff, not_exists, not_and]
    intro i hi hk
    have := (digits_getElem w p k i).mpr ⟨hi, hk⟩
    rw [h] at this; simp at this
  · obtain ⟨hi, hk⟩ := (digits_getElem w p k i).mp h
    simp only [Option.map_some, Option.getD_some]
    constructor
    · intro h1
      refine ⟨i, hi, hk, ?_⟩
      unfold Spec.tokDigit at h1; split at h1 <;> simp_all
    · rintro ⟨i', hi', hk', ht⟩
      have : (segP w 1 p)[k]? = some i' := (digits_getElem w p k i').mpr ⟨hi', hk'⟩
      rw [h] at this; cases this
      simp [Spec.tokDigit, ht]

/-- **Values of numbers, bit by bit.** -/
theorem val_eq_iff (p p' : Pos w) : val w p = val w p' ↔ ∀ k, Bit w p k ↔ Bit w p' k := by
  rw [val_eq_ofDigits, val_eq_ofDigits, ofDigits_eq_iff (digs_lt w p) (digs_lt w p')]
  simp only [digs_getD]

end Word

end MP

end PF
