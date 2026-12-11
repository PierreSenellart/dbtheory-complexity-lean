import Mathlib

/-!
# Sorted lists
-/

namespace Proof

/-- Two lists sorted by an asymmetric relation, with the same members, are equal. -/
theorem pairwise_eq {α : Type} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      (∀ a ∈ l₁, ∀ b ∈ l₁, R a b → ¬R b a) → l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], b :: _, _, _, h, _ => absurd ((h b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, h, _ => absurd ((h a).mp (by simp)) (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, h, hasym => by
    rw [List.pairwise_cons] at h₁ h₂
    have hirr : ∀ x ∈ a :: t₁, ¬R x x := fun x hx hxx => hasym x hx x hx hxx hxx
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ t₂ := by
        rcases List.mem_cons.mp ((h a).mp (by simp)) with h' | h'
        · exact absurd h' hne
        · exact h'
      have hb : b ∈ t₁ := by
        rcases List.mem_cons.mp ((h b).mpr (by simp)) with h' | h'
        · exact absurd h'.symm hne
        · exact h'
      exact hasym a (by simp) b (by simp [hb]) (h₁.1 b hb) (h₂.1 a ha)
    subst hab
    congr 1
    refine pairwise_eq h₁.2 h₂.2 (fun x => ?_) (fun x hx y hy => hasym x (by simp [hx]) y (by simp [hy]))
    constructor
    · intro hx
      have hne : x ≠ a := fun e => hirr a (by simp) (e ▸ h₁.1 x hx)
      rcases List.mem_cons.mp ((h x).mp (by simp [hx])) with h' | h'
      · exact absurd h' hne
      · exact h'
    · intro hx
      have hne : x ≠ a := fun e => hirr a (by simp) (e ▸ h₂.1 x hx)
      rcases List.mem_cons.mp ((h x).mpr (by simp [hx])) with h' | h'
      · exact absurd h' hne
      · exact h'

/-- A finite set with a strict total order on it can be listed in increasing
order. -/
theorem exists_sorted {α : Type} [DecidableEq α] (R : α → α → Prop) :
    ∀ (n : ℕ) (X : Finset α), X.card = n → (∀ x ∈ X, ¬R x x) →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, R x y → R y z → R x z) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → R x y ∨ R y x) →
      ∃ l : List α, l.Pairwise R ∧ ∀ x, x ∈ l ↔ x ∈ X := by
  classical
  intro n
  induction n with
  | zero =>
    intro X hX _ _ _
    refine ⟨[], List.Pairwise.nil, fun x => ?_⟩
    rw [Finset.card_eq_zero] at hX
    simp [hX]
  | succ n ih =>
    intro X hX hirr htr htot
    have hne : X.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image X (fun m => (X.filter (R · m)).card) hne
    have hmin' : ∀ x ∈ X, ¬R x m := by
      intro x hx hxm
      have hlt : (X.filter (R · x)).card < (X.filter (R · m)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨x, by simp [hx, hxm], by simp [hirr x hx]⟩
        · intro y hy
          simp only [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, htr y hy.1 x hx m hm hy.2 hxm⟩
      have := hmin x hx
      omega
    obtain ⟨l, hl1, hl2⟩ := ih (X.erase m) (by rw [Finset.card_erase_of_mem hm]; omega)
      (fun x hx => hirr x (Finset.mem_of_mem_erase hx))
      (fun x hx y hy z hz => htr x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) z
        (Finset.mem_of_mem_erase hz))
      (fun x hx y hy => htot x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    refine ⟨m :: l, List.pairwise_cons.mpr ⟨fun y hy => ?_, hl1⟩, fun x => ?_⟩
    · have hy' := (hl2 y).mp hy
      have hym : y ≠ m := Finset.ne_of_mem_erase hy'
      rcases htot m hm y (Finset.mem_of_mem_erase hy') hym.symm with h | h
      · exact h
      · exact absurd h (hmin' y (Finset.mem_of_mem_erase hy'))
    · simp only [List.mem_cons, hl2, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, h⟩)
        · exact hm
        · exact h
      · intro hx
        by_cases hxm : x = m
        · exact Or.inl hxm
        · exact Or.inr ⟨hxm, hx⟩

/-- In a list sorted by an asymmetric relation, the relation between two entries
determines the order of their indices. -/
theorem pairwise_index_lt {α : Type} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R)
    (hasym : ∀ a ∈ l, ∀ b ∈ l, R a b → ¬R b a) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : R l[i] l[j]) : i < j := by
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · exact h'
  · subst h'
    exact absurd h (hasym _ (List.getElem_mem _) _ (List.getElem_mem _) h)
  · exact absurd (List.pairwise_iff_getElem.mp hl j i hj hi h') (hasym _ (List.getElem_mem _) _
      (List.getElem_mem _) h)

/-- A list sorted by an irreflexive relation has no duplicates. -/
theorem nodup_of_pairwise {α : Type} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R)
    (hirr : ∀ a ∈ l, ¬R a a) : l.Nodup := by
  refine List.Pairwise.imp_of_mem ?_ hl
  intro a b ha _ hab e
  subst e
  exact hirr a ha hab

end Proof
