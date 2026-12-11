import Spec

/-!
# Generic tools for producing the structure of a word

* `KLt`: the strict lexicographic order on keys (lists of tags and elements);
* `iso_of_enum`: a structure enumerated by a duplicate-free complete list, in the order
  of its `le` relation, with letters read off a function, is the structure of the word
  of these letters;
* `numeral_value`: a binary numeral with a leading `1` is the numeral of its value.
-/

namespace Proof

open FirstOrder Language Structure Spec

/-! ### Keys -/

section Keys

variable {A : Type} [LinearOrder A]

/-- Strict lexicographic order on keys. -/
def KLt : List (ℕ ⊕ A) → List (ℕ ⊕ A) → Prop
  | .inl a :: r, .inl b :: s => a < b ∨ (a = b ∧ KLt r s)
  | .inr a :: r, .inr b :: s => a < b ∨ (a = b ∧ KLt r s)
  | _, _ => False

theorem KLt_irrefl : ∀ k : List (ℕ ⊕ A), ¬ KLt k k
  | [] => by simp [KLt]
  | .inl a :: r => by simp [KLt, KLt_irrefl r]
  | .inr a :: r => by simp [KLt, KLt_irrefl r]

theorem KLt_asymm : ∀ k k' : List (ℕ ⊕ A), KLt k k' → ¬ KLt k' k
  | [], _, h => by simp [KLt] at h
  | _ :: _, [], h => by cases ‹ℕ ⊕ A› <;> simp [KLt] at h
  | .inl a :: r, .inl b :: s, h => by
    simp only [KLt] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · intro h'; rcases h' with h' | ⟨h', -⟩ <;> omega
    · have := KLt_asymm r s h
      intro h'; rcases h' with h' | ⟨-, h'⟩
      · omega
      · exact this h'
  | .inr a :: r, .inr b :: s, h => by
    simp only [KLt] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · intro h'; rcases h' with h' | ⟨h', -⟩
      · exact lt_asymm h h'
      · exact lt_irrefl _ (h' ▸ h)
    · have := KLt_asymm r s h
      intro h'; rcases h' with h' | ⟨-, h'⟩
      · exact lt_irrefl _ h'
      · exact this h'
  | .inl a :: r, .inr b :: s, h => by simp [KLt] at h
  | .inr a :: r, .inl b :: s, h => by simp [KLt] at h

theorem KLt_append_left : ∀ (p p' r r' : List (ℕ ⊕ A)), p.length = p'.length → KLt p p' →
    KLt (p ++ r) (p' ++ r')
  | [], _, _, _, _, h => by simp [KLt] at h
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | .inl a :: p, .inl b :: p', r, r', hl, h => by
    simp only [KLt, List.cons_append] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, KLt_append_left p p' r r' (by simpa using hl) h⟩
  | .inr a :: p, .inr b :: p', r, r', hl, h => by
    simp only [KLt, List.cons_append] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, KLt_append_left p p' r r' (by simpa using hl) h⟩
  | .inl a :: p, .inr b :: p', _, _, _, h => by simp [KLt] at h
  | .inr a :: p, .inl b :: p', _, _, _, h => by simp [KLt] at h

theorem KLt_append_right : ∀ (p r r' : List (ℕ ⊕ A)), KLt r r' → KLt (p ++ r) (p ++ r')
  | [], _, _, h => h
  | .inl a :: p, r, r', h => by
    simp only [KLt, List.cons_append, lt_irrefl, true_and, false_or]
    exact KLt_append_right p r r' h
  | .inr a :: p, r, r', h => by
    simp only [KLt, List.cons_append, lt_irrefl, true_and, false_or]
    exact KLt_append_right p r r' h

/-- Sortedness of a product of sorted lists, ordered lexicographically. -/
theorem pairwise_flatMap_key {α β : Type} (l : List α) (f : α → List β)
    (ka : α → List (ℕ ⊕ A)) (kb : β → List (ℕ ⊕ A)) (key : β → List (ℕ ⊕ A)) (n : ℕ)
    (hlen : ∀ a, (ka a).length = n)
    (hkey : ∀ a ∈ l, ∀ b ∈ f a, key b = ka a ++ kb b)
    (hl : l.Pairwise fun a a' => KLt (ka a) (ka a'))
    (hf : ∀ a ∈ l, (f a).Pairwise fun b b' => KLt (kb b) (kb b')) :
    (l.flatMap f).Pairwise fun b b' => KLt (key b) (key b') := by
  rw [List.pairwise_flatMap]
  refine ⟨fun a ha => ?_, ?_⟩
  · refine (hf a ha).imp_of_mem fun {b b'} hb hb' h => ?_
    rw [hkey a ha b hb, hkey a ha b' hb']
    exact KLt_append_right _ _ _ h
  · refine List.Pairwise.imp_of_mem (fun {a a'} ha ha' h b hb b' hb' => ?_) hl
    rw [hkey a ha b hb, hkey a' ha' b' hb']
    exact KLt_append_left _ _ _ _ (by rw [hlen, hlen]) h

theorem pairwise_map_key {α β : Type} (l : List α) (g : α → β) (ka : α → List (ℕ ⊕ A))
    (key : β → List (ℕ ⊕ A)) (hkey : ∀ a ∈ l, key (g a) = ka a)
    (hl : l.Pairwise fun a a' => KLt (ka a) (ka a')) :
    (l.map g).Pairwise fun b b' => KLt (key b) (key b') := by
  rw [List.pairwise_map]
  exact hl.imp_of_mem fun ha ha' h => by rw [hkey _ ha, hkey _ ha']; exact h

/-- A sorted list of elements of a linear order, read as one-component keys. -/
theorem pairwise_KLt_inr (l : List A) (hl : l.Pairwise (· < ·)) :
    l.Pairwise fun a b => KLt [Sum.inr a] [Sum.inr b] :=
  hl.imp fun h => by simp [KLt, h]

end Keys

/-! ### The structure of a word, from an enumeration -/

section Iso

variable {U : Type} [L.Structure U]

theorem iso_of_enum (l : List U) (hnd : l.Nodup) (hall : ∀ x, x ∈ l) (f : U → Letter)
    (hle : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), Spec.Le l[i] l[j] ↔ i ≤ j)
    (hlet : ∀ c x, Spec.Has c x ↔ f x = c) :
    Nonempty (U ≃[L] Fin (wordPres (l.map f)).card) := by
  classical
  have hcard : (wordPres (l.map f)).card = l.length := by simp [wordPres]
  let e : Fin l.length ≃ U := hnd.getEquivOfForallMemList l hall
  let e' : U ≃ Fin (wordPres (l.map f)).card := e.symm.trans (finCongr hcard.symm)
  have he' : ∀ x, ((e' x : ℕ)) = (e.symm x : ℕ) := fun x => rfl
  have hget : ∀ x, l[(e.symm x : ℕ)] = x := fun x => by
    have := e.apply_symm_apply x
    simpa [e, List.Nodup.getEquivOfForallMemList] using this
  refine ⟨⟨e', fun f => isEmptyElim f, fun {n} R x => ?_⟩⟩
  cases R with
  | le =>
    change RelMap leSym (e' ∘ x) ↔ RelMap leSym x
    rw [relMap_le_wordPres]
    have h1 : RelMap leSym x ↔ Spec.Le (x 0) (x 1) := by
      simp only [Spec.Le]; rw [vec2_eta]
    rw [h1, Fin.le_def]
    simp only [Function.comp_apply, he']
    rw [← hle _ _ (e.symm (x 0)).isLt (e.symm (x 1)).isLt, hget, hget]
  | letter c =>
    change RelMap (letSym c) (e' ∘ x) ↔ RelMap (letSym c) x
    rw [relMap_letter_wordPres]
    have h1 : RelMap (letSym c) x ↔ Spec.Has c (x 0) := by
      simp only [Spec.Has]; rw [vec1_eta]
    rw [h1, hlet]
    have key : ∀ y : U, ∀ (i : Fin (List.map f l).length), (i : ℕ) = (e.symm y : ℕ) →
        (List.map f l).get i = f y := by
      intro y i hi
      rw [List.get_eq_getElem, List.getElem_map]
      congr 1
      conv_rhs => rw [← hget y]
      simp [hi]
    exact Eq.congr_left (key (x 0) (e' (x 0)) (he' _))

/-- `Le` on an enumeration sorted for a strict order that `Le` refines. -/
theorem hle_of_sorted {K : Type} (l : List U) (key : U → K) (R : K → K → Prop)
    (hirr : ∀ k, ¬ R k k) (hasymm : ∀ k k', R k k' → ¬ R k' k)
    (hLe : ∀ x y, Spec.Le x y ↔ R (key x) (key y) ∨ x = y)
    (hs : l.Pairwise fun a b => R (key a) (key b)) :
    ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), Spec.Le l[i] l[j] ↔ i ≤ j := by
  intro i j hi hj
  rw [hLe]
  have hp := List.pairwise_iff_getElem.mp hs
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨fun _ => h.le, fun _ => Or.inl (hp i j hi hj h)⟩
  · exact ⟨fun _ => le_rfl, fun _ => Or.inr rfl⟩
  · have h1 := hp j i hj hi h
    refine ⟨fun h2 => ?_, fun h2 => absurd h2 (by omega)⟩
    rcases h2 with h2 | h2
    · exact absurd h2 (hasymm _ _ h1)
    · rw [h2] at h1; exact absurd h1 (hirr _)

end Iso

/-! ### Numerals with a leading one -/

theorem numeral_value (l : List Letter) (hl : ∀ c ∈ l, c = .bit0 ∨ c = .bit1) :
    numeral (value (.bit1 :: l)) = .bit1 :: l := by
  set ds := (Letter.bit1 :: l).reverse.map digitVal with hds
  have hlt : ∀ x ∈ ds, x < 2 := by
    intro x hx
    simp only [hds, List.mem_map, List.mem_reverse] at hx
    obtain ⟨c, -, rfl⟩ := hx
    cases c <;> simp [digitVal]
  have hlast : ∀ h : ds ≠ [], ds.getLast h ≠ 0 := by
    intro h
    simp [hds, List.getLast_map, digitVal]
  have hdig : Nat.digits 2 (value (.bit1 :: l)) = ds := Nat.digits_ofDigits 2 (by norm_num) ds hlt hlast
  have hne : value (.bit1 :: l) ≠ 0 := by
    intro h0
    rw [h0, Nat.digits_zero] at hdig
    simp [hds] at hdig
  rw [numeral, if_neg hne, hdig, hds, ← List.map_reverse, List.reverse_reverse, List.map_map]
  have : ∀ c ∈ Letter.bit1 :: l, (digitLetter ∘ digitVal) c = c := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · rcases hl c hc with rfl | rfl <;> rfl
  rw [List.map_congr_left this, List.map_id']

end Proof
