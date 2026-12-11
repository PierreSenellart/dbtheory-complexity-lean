import Proof.Sorted

/-!
# Aligning two chains by rank

A relation `N` between two finite chains is the *rank alignment* (it relates the
`i`-th element of the first chain to the `j`-th element of the second iff `i = j`)
iff it is a monotone partial bijection between initial segments that is maximal:
first-order conditions, which is how an existential second-order sentence certifies
that two numbers, or two strings, are equal.
-/

namespace AMProof

variable {α β : Type*}

/-- The first-order conditions of a rank alignment. -/
def RA (N : α → β → Prop) (C1 : α → Prop) (C2 : β → Prop) (R1 : α → α → Prop)
    (R2 : β → β → Prop) : Prop :=
  (∀ x y y', C1 x → C2 y → C2 y' → N x y → N x y' → y = y') ∧
  (∀ x x' y, C1 x → C1 x' → C2 y → N x y → N x' y → x = x') ∧
  (∀ x x' y y', C1 x → C1 x' → C2 y → C2 y' → N x y → N x' y' → R1 x x' → R2 y y') ∧
  (∀ x x' y, C1 x → C1 x' → C2 y → N x y → R1 x' x → ∃ y', C2 y' ∧ N x' y') ∧
  (∀ x y y', C1 x → C2 y → C2 y' → N x y → R2 y' y → ∃ x', C1 x' ∧ N x' y') ∧
  ((∀ x, C1 x → ∃ y, C2 y ∧ N x y) ∨ (∀ y, C2 y → ∃ x, C1 x ∧ N x y))

variable {N : α → β → Prop} {C1 : α → Prop} {C2 : β → Prop} {R1 : α → α → Prop}
  {R2 : β → β → Prop} {l1 : List α} {l2 : List β}

theorem ra_iff (has1 : ∀ a b, R1 a b → ¬ R1 b a) (has2 : ∀ a b, R2 a b → ¬ R2 b a)
    (h1 : IsChain R1 C1 l1) (h2 : IsChain R2 C2 l2) :
    RA N C1 C2 R1 R2 ↔
      ∀ i j (hi : i < l1.length) (hj : j < l2.length), N l1[i] l2[j] ↔ i = j := by
  have m1 : ∀ i (hi : i < l1.length), C1 l1[i] := fun i hi => (h1.2 _).mp (List.getElem_mem _)
  have m2 : ∀ j (hj : j < l2.length), C2 l2[j] := fun j hj => (h2.2 _).mp (List.getElem_mem _)
  have e1 : ∀ x, C1 x → ∃ i, ∃ hi : i < l1.length, l1[i] = x := fun x hx =>
    List.mem_iff_getElem.mp ((h1.2 x).mpr hx)
  have e2 : ∀ y, C2 y → ∃ j, ∃ hj : j < l2.length, l2[j] = y := fun y hy =>
    List.mem_iff_getElem.mp ((h2.2 y).mpr hy)
  constructor
  · rintro ⟨hfun, hinj, hmono, hdom, hran, hmax⟩
    have claim : ∀ i (hi : i < l1.length) j (hj : j < l2.length), N l1[i] l2[j] → j = i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi j hj hN
        apply le_antisymm
        · by_contra hlt
          push Not at hlt
          obtain ⟨x', hx', hN'⟩ := hran _ _ _ (m1 i hi) (m2 j hj) (m2 i (by omega)) hN
            ((chain_rel_iff has2 h2.1 (by omega) hj).mpr hlt)
          obtain ⟨i'', hi'', rfl⟩ := e1 x' hx'
          rcases lt_trichotomy i'' i with h | rfl | h
          · have := ih i'' h hi'' i (by omega) hN'
            omega
          · have := hfun _ _ _ (m1 i'' hi'') (m2 j hj) (m2 i'' (by omega)) hN hN'
            rw [chain_getElem_inj has2 h2.1] at this
            omega
          · have := hmono _ _ _ _ (m1 i hi) (m1 i'' hi'') (m2 j hj) (m2 i (by omega)) hN hN'
              ((chain_rel_iff has1 h1.1 hi hi'').mpr h)
            rw [chain_rel_iff has2 h2.1] at this
            omega
        · rcases Nat.eq_zero_or_pos i with h0 | hpos
          · omega
          · obtain ⟨y', hy', hN'⟩ := hdom _ _ _ (m1 i hi) (m1 (i - 1) (by omega)) (m2 j hj) hN
              ((chain_rel_iff has1 h1.1 (by omega) hi).mpr (by omega))
            obtain ⟨j', hj', rfl⟩ := e2 y' hy'
            have hj'i := ih (i - 1) (by omega) (by omega) j' hj' hN'
            have := hmono _ _ _ _ (m1 (i - 1) (by omega)) (m1 i hi) (m2 j' hj') (m2 j hj) hN' hN
              ((chain_rel_iff has1 h1.1 (by omega) hi).mpr (by omega))
            rw [chain_rel_iff has2 h2.1] at this
            omega
    intro i j hi hj
    refine ⟨fun hN => (claim i hi j hj hN).symm, ?_⟩
    rintro rfl
    rcases hmax with hall | hall
    · obtain ⟨y, hy, hN⟩ := hall _ (m1 i hi)
      obtain ⟨j', hj', rfl⟩ := e2 y hy
      have := claim i hi j' hj' hN
      subst this
      exact hN
    · obtain ⟨x, hx, hN⟩ := hall _ (m2 i hj)
      obtain ⟨i', hi', rfl⟩ := e1 x hx
      have := claim i' hi' i hj hN
      subst this
      exact hN
  · intro H
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y y' hx hy hy' hN hN'
      obtain ⟨i, hi, rfl⟩ := e1 x hx
      obtain ⟨j, hj, rfl⟩ := e2 y hy
      obtain ⟨j', hj', rfl⟩ := e2 y' hy'
      have := (H i j hi hj).mp hN
      have := (H i j' hi hj').mp hN'
      subst_vars
      rfl
    · intro x x' y hx hx' hy hN hN'
      obtain ⟨i, hi, rfl⟩ := e1 x hx
      obtain ⟨i', hi', rfl⟩ := e1 x' hx'
      obtain ⟨j, hj, rfl⟩ := e2 y hy
      have := (H i j hi hj).mp hN
      have := (H i' j hi' hj).mp hN'
      subst_vars
      rfl
    · intro x x' y y' hx hx' hy hy' hN hN' hR
      obtain ⟨i, hi, rfl⟩ := e1 x hx
      obtain ⟨i', hi', rfl⟩ := e1 x' hx'
      obtain ⟨j, hj, rfl⟩ := e2 y hy
      obtain ⟨j', hj', rfl⟩ := e2 y' hy'
      have := (H i j hi hj).mp hN
      have := (H i' j' hi' hj').mp hN'
      subst_vars
      rw [chain_rel_iff has1 h1.1] at hR
      rw [chain_rel_iff has2 h2.1]
      exact hR
    · intro x x' y hx hx' hy hN hR
      obtain ⟨i, hi, rfl⟩ := e1 x hx
      obtain ⟨i', hi', rfl⟩ := e1 x' hx'
      obtain ⟨j, hj, rfl⟩ := e2 y hy
      have := (H i j hi hj).mp hN
      subst this
      rw [chain_rel_iff has1 h1.1] at hR
      exact ⟨l2[i'], m2 _ (by omega), (H _ _ _ _).mpr rfl⟩
    · intro x y y' hx hy hy' hN hR
      obtain ⟨i, hi, rfl⟩ := e1 x hx
      obtain ⟨j, hj, rfl⟩ := e2 y hy
      obtain ⟨j', hj', rfl⟩ := e2 y' hy'
      have := (H i j hi hj).mp hN
      subst this
      rw [chain_rel_iff has2 h2.1] at hR
      exact ⟨l1[j'], m1 _ (by omega), (H _ _ _ _).mpr rfl⟩
    · rcases le_total l1.length l2.length with hle | hle
      · left
        intro x hx
        obtain ⟨i, hi, rfl⟩ := e1 x hx
        exact ⟨l2[i], m2 _ (by omega), (H _ _ _ _).mpr rfl⟩
      · right
        intro y hy
        obtain ⟨j, hj, rfl⟩ := e2 y hy
        exact ⟨l1[j], m1 _ (by omega), (H _ _ _ _).mpr rfl⟩

end AMProof
