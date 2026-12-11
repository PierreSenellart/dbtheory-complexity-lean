import Proof.Comb

/-!
# The items of the literal relation, in order
-/

open Problem Spec FirstOrder Language DescriptiveComplexity DescriptiveComplexity.Pcp

namespace Proof

section Items

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- An item: a kind and three coordinates. -/
abbrev Item (A : Type) := Fin 5 × (Fin 3 → A)

/-- The least element. -/
noncomputable def amin (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  Finset.univ.min' Finset.univ_nonempty

theorem amin_le (a : A) : amin A ≤ a := Finset.min'_le _ _ (Finset.mem_univ a)

/-- The items of the literal relation. -/
def ValidItem : Item A → Prop
  | (k, x) =>
    if k = 0 then DomG (x 0) ∧ x 1 = amin A ∧ x 2 = amin A
    else if k = 1 then UAt (x 0) (x 1) (x 2)
    else if k = 2 then VAt (x 0) (x 1) (x 2)
    else if k = 3 then Ord (x 0) (x 1) ∧ x 2 = amin A
    else x 1 = amin A ∧ x 2 = amin A

/-- The lexicographic order of items. -/
def itemLt (a b : Item A) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2 0 < b.2 0 ∨ (a.2 0 = b.2 0 ∧
    (a.2 1 < b.2 1 ∨ (a.2 1 = b.2 1 ∧ a.2 2 < b.2 2)))))

omit [Language.pcp.Structure A] [Fintype A] [Nonempty A] in
theorem itemLt_irrefl (a : Item A) : ¬itemLt a a := by
  simp [itemLt]

/-- The lexicographic key of an item. -/
def key (a : Item A) : Lex (Fin 5 × Lex (A × Lex (A × A))) :=
  toLex (a.1, toLex (a.2 0, toLex (a.2 1, a.2 2)))

omit [Language.pcp.Structure A] [Fintype A] [Nonempty A] in
theorem itemLt_iff (a b : Item A) : itemLt a b ↔ key a < key b := by
  simp only [itemLt, key, Prod.Lex.toLex_lt_toLex]

omit [Language.pcp.Structure A] [Fintype A] [Nonempty A] in
theorem itemLt_trans {a b c : Item A} (h1 : itemLt a b) (h2 : itemLt b c) : itemLt a c := by
  rw [itemLt_iff] at *; exact lt_trans h1 h2

omit [Language.pcp.Structure A] [Fintype A] [Nonempty A] in
theorem itemLt_asymm {a b : Item A} (h1 : itemLt a b) (h2 : itemLt b a) : False :=
  itemLt_irrefl a (itemLt_trans h1 h2)

omit [Language.pcp.Structure A] [Fintype A] [Nonempty A] in
theorem itemLt_total {a b : Item A} (h : a ≠ b) : itemLt a b ∨ itemLt b a := by
  obtain ⟨k, x⟩ := a
  obtain ⟨k', y⟩ := b
  simp only [itemLt]
  rcases lt_trichotomy k k' with h1 | rfl | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy (x 0) (y 0) with h2 | e2 | h2
    · exact Or.inl (Or.inr ⟨rfl, Or.inl h2⟩)
    · rcases lt_trichotomy (x 1) (y 1) with h3 | e3 | h3
      · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨e2, Or.inl h3⟩⟩)
      · rcases lt_trichotomy (x 2) (y 2) with h4 | e4 | h4
        · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨e2, Or.inr ⟨e3, h4⟩⟩⟩)
        · exfalso; apply h
          congr 1
          funext i; fin_cases i <;> assumption
        · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨e2.symm, Or.inr ⟨e3.symm, h4⟩⟩⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨e2.symm, Or.inl h3⟩⟩)
    · exact Or.inr (Or.inr ⟨rfl, Or.inl h2⟩)
  · exact Or.inr (Or.inl h1)

theorem exists_items : ∃ l : List (Item A), l.Pairwise itemLt ∧ ∀ a, a ∈ l ↔ ValidItem a := by
  classical
  obtain ⟨l, h1, h2⟩ := exists_sorted (itemLt (A := A)) _ (Finset.univ.filter ValidItem) rfl
    (fun a _ => itemLt_irrefl a) (fun _ _ _ _ _ _ => itemLt_trans)
    (fun _ _ _ _ h => itemLt_total h)
  exact ⟨l, h1, fun a => by simpa using h2 a⟩

/-- The valid items, in increasing order. -/
noncomputable def items (A : Type) [Language.pcp.Structure A] [LinearOrder A] [Fintype A]
    [Nonempty A] : List (Item A) :=
  Classical.choose (exists_items (A := A))

theorem items_pw : (items A).Pairwise itemLt := (Classical.choose_spec (exists_items (A := A))).1

theorem mem_items (a : Item A) : a ∈ items A ↔ ValidItem a :=
  (Classical.choose_spec (exists_items (A := A))).2 a

theorem items_nodup : (items A).Nodup :=
  nodup_of_pairwise items_pw (fun a _ => itemLt_irrefl a)

open Classical in
/-- The index of an item. -/
noncomputable def idx (a : Item A) : ℕ := (items A).idxOf a

theorem idx_lt {a : Item A} (h : ValidItem a) : idx a < (items A).length :=
  List.idxOf_lt_length_iff.mpr ((mem_items a).mpr h)

theorem items_idx {a : Item A} (h : ValidItem a) : (items A)[idx a]'(idx_lt h) = a := by
  classical
  exact List.getElem_idxOf (idx_lt h)

theorem idx_getElem (i : ℕ) (hi : i < (items A).length) : idx (items A)[i] = i := by
  classical
  exact items_nodup.idxOf_getElem i hi

theorem valid_getElem (i : ℕ) (hi : i < (items A).length) : ValidItem (items A)[i] :=
  (mem_items _).mp (List.getElem_mem hi)

theorem idx_lt_iff {a b : Item A} (ha : ValidItem a) (hb : ValidItem b) :
    idx a < idx b ↔ itemLt a b := by
  constructor
  · intro h
    have := List.pairwise_iff_getElem.mp items_pw _ _ (idx_lt ha) (idx_lt hb) h
    rwa [items_idx ha, items_idx hb] at this
  · intro h
    rw [← items_idx ha, ← items_idx hb] at h
    exact pairwise_index_lt items_pw (fun x _ y _ h h' => itemLt_asymm h h') _ _ h

theorem idx_inj {a b : Item A} (ha : ValidItem a) (hb : ValidItem b) (h : idx a = idx b) :
    a = b := by
  rw [← items_idx ha, ← items_idx hb]
  simp only [h]

theorem idx_zero_iff {a : Item A} (ha : ValidItem a) :
    idx a = 0 ↔ ∀ z, ValidItem z → ¬itemLt z a := by
  constructor
  · intro h z hz hlt
    have := (idx_lt_iff hz ha).mpr hlt
    omega
  · intro h
    by_contra hne
    have h0 : 0 < (items A).length := by have := idx_lt ha; omega
    have hv := valid_getElem 0 h0
    apply h _ hv
    rw [← idx_lt_iff hv ha, idx_getElem]
    omega

theorem idx_last_iff {a : Item A} (ha : ValidItem a) :
    idx a + 1 = (items A).length ↔ ∀ z, ValidItem z → ¬itemLt a z := by
  have hlt := idx_lt ha
  constructor
  · intro h z hz hl
    have := (idx_lt_iff ha hz).mpr hl
    have := idx_lt hz
    omega
  · intro h
    by_contra hne
    have hv := valid_getElem (A := A) (idx a + 1) (by omega)
    apply h _ hv
    rw [← idx_lt_iff ha hv, idx_getElem]
    omega

theorem idx_succ_iff {a b : Item A} (ha : ValidItem a) (hb : ValidItem b) :
    idx b = idx a + 1 ↔ itemLt a b ∧ ∀ z, ValidItem z → ¬(itemLt a z ∧ itemLt z b) := by
  constructor
  · intro h
    refine ⟨(idx_lt_iff ha hb).mp (by omega), ?_⟩
    rintro z hz ⟨h1, h2⟩
    have := (idx_lt_iff ha hz).mpr h1
    have := (idx_lt_iff hz hb).mpr h2
    omega
  · rintro ⟨h1, h2⟩
    have := (idx_lt_iff ha hb).mpr h1
    by_contra hne
    have hv := valid_getElem (A := A) (idx a + 1) (by have := idx_lt hb; omega)
    apply h2 _ hv
    rw [← idx_lt_iff ha hv, ← idx_lt_iff hv hb, idx_getElem]
    omega

/-! ### Values -/

/-- The rank of an element. -/
noncomputable def rank (a : A) : ℕ := (Finset.univ.filter (· < a)).card

/-- The value of an element: one bit, at position `5 + rank`. -/
noncomputable def vl (a : A) : ℕ := 2 ^ (5 + rank a)

omit [Language.pcp.Structure A] [Nonempty A] in
theorem rank_lt_of_lt {a b : A} (h : a < b) : rank a < rank b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [h], by simp⟩
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact lt_trans hc h

omit [Language.pcp.Structure A] [Nonempty A] in
theorem rank_lt_iff {a b : A} : rank a < rank b ↔ a < b := by
  constructor
  · intro h
    by_contra hn
    rcases (not_lt.mp hn).lt_or_eq with h' | h'
    · have := rank_lt_of_lt h'; omega
    · subst h'; omega
  · exact rank_lt_of_lt

omit [Language.pcp.Structure A] [Nonempty A] in
theorem rank_inj : Function.Injective (rank (A := A)) := by
  intro a b h
  rcases lt_trichotomy a b with h' | h' | h'
  · have := rank_lt_of_lt h'; omega
  · exact h'
  · have := rank_lt_of_lt h'; omega

omit [Language.pcp.Structure A] [Nonempty A] in
theorem rank_lt_card (a : A) : rank a < Fintype.card A := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
  exact ⟨a, Finset.mem_univ _, by simp⟩

omit [Language.pcp.Structure A] [Nonempty A] in
theorem rank_surj (r : ℕ) (hr : r < Fintype.card A) : ∃ a : A, rank a = r := by
  classical
  have hsub : Finset.univ.image (rank (A := A)) ⊆ Finset.range (Fintype.card A) := by
    intro x hx; simp only [Finset.mem_image] at hx
    obtain ⟨a, -, rfl⟩ := hx; simpa using rank_lt_card a
  have hcard : (Finset.range (Fintype.card A)).card ≤ (Finset.univ.image (rank (A := A))).card := by
    rw [Finset.card_image_of_injective _ rank_inj]; simp
  have := Finset.eq_of_subset_of_card_le hsub hcard
  have hm : r ∈ Finset.univ.image (rank (A := A)) := by rw [this]; simpa using hr
  simpa using hm

omit [Language.pcp.Structure A] [Nonempty A] in
theorem vl_inj : Function.Injective (vl (A := A)) := by
  intro a b h
  apply rank_inj
  have := Nat.pow_right_injective (le_refl 2) h
  simpa using this

/-- The tuple of an item. -/
noncomputable def tupleOf (it : Item A) : List ℕ :=
  [it.1.val + 1, vl (it.2 0),
    if it.1.val = 1 ∨ it.1.val = 2 ∨ it.1.val = 3 then vl (it.2 1) else 0,
    if it.1.val = 1 ∨ it.1.val = 2 then vl (it.2 2) else 0]

/-- The literal relation, in order. -/
noncomputable def lits (A : Type) [Language.pcp.Structure A] [LinearOrder A] [Fintype A]
    [Nonempty A] : List (List ℕ) := (items A).map tupleOf

theorem validItem_iff (k : Fin 5) (x : Fin 3 → A) : ValidItem (k, x) ↔
    (k = 0 ∧ DomG (x 0) ∧ x 1 = amin A ∧ x 2 = amin A) ∨ (k = 1 ∧ UAt (x 0) (x 1) (x 2)) ∨
    (k = 2 ∧ VAt (x 0) (x 1) (x 2)) ∨ (k = 3 ∧ Ord (x 0) (x 1) ∧ x 2 = amin A) ∨
    (k = 4 ∧ x 1 = amin A ∧ x 2 = amin A) := by
  simp only [ValidItem]
  fin_cases k <;> simp

theorem mem_lits (t : List ℕ) : t ∈ lits A ↔ t ∈ LitSet (vl (A := A)) := by
  simp only [lits, List.mem_map, mem_items, LitSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, x⟩, hv, rfl⟩
    rw [validItem_iff] at hv
    rcases hv with ⟨rfl, h, h1, h2⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h, h2⟩ | ⟨rfl, h1, h2⟩
    · exact Or.inl ⟨x 0, h, by simp [tupleOf]⟩
    · exact Or.inr (Or.inl ⟨x 0, x 1, x 2, h, by simp [tupleOf]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x 0, x 1, x 2, h, by simp [tupleOf]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x 0, x 1, h, by simp [tupleOf]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x 0, by simp [tupleOf]⟩)))
  · rintro (⟨d, h, rfl⟩ | ⟨d, p, c, h, rfl⟩ | ⟨d, p, c, h, rfl⟩ | ⟨a, b, h, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(0, ![d, amin A, amin A]), by simp [validItem_iff, h], by simp [tupleOf]⟩
    · exact ⟨(1, ![d, p, c]), by simp [validItem_iff, h], by simp [tupleOf]⟩
    · exact ⟨(2, ![d, p, c]), by simp [validItem_iff, h], by simp [tupleOf]⟩
    · exact ⟨(3, ![a, b, amin A]), by simp [validItem_iff, h], by simp [tupleOf]⟩
    · exact ⟨(4, ![a, amin A, amin A]), by simp [validItem_iff], by simp [tupleOf]⟩

theorem lits_len : ∀ t ∈ lits A, t.length = 4 := by
  intro t ht
  simp only [lits, List.mem_map] at ht
  obtain ⟨_, _, rfl⟩ := ht
  rfl

theorem items_pos : 0 < (items A).length := by
  have hv : ValidItem ((4 : Fin 5), ![Classical.arbitrary A, amin A, amin A]) := by
    simp [validItem_iff]
  have := idx_lt hv
  omega

end Items

end Proof
