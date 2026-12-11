import Proof.Interp

/-!
# The interpreted structure is well-formed
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

variable {q : Problem.Param} {A : Type} [Language.graph.Structure A] [LinearOrder A]

theorem rkey_inj (b b' : B q A) (h : isRowTag b.1.1 = true) (h' : isRowTag b'.1.1 = true)
    (hk : rkey b.1 = rkey b'.1) : b = b' := by
  obtain ⟨⟨t1, w1⟩, h1⟩ := b
  obtain ⟨⟨t2, w2⟩, h2⟩ := b'
  simp only [rkey, toLex_inj, Prod.mk.injEq] at hk
  obtain ⟨hg, ⟨e0, e1⟩, hs⟩ := hk
  have ht : t1 = t2 := by
    cases t1 <;> cases t2 <;> simp_all [grp, sub, isRowTag]
  subst ht
  have hw : w1 = w2 := by
    funext i; fin_cases i
    · exact e0
    · exact e1
  subst hw
  rfl

theorem ckey_inj (b b' : B q A) (h : isRowTag b.1.1 = false) (h' : isRowTag b'.1.1 = false)
    (hk : ckey b.1 = ckey b'.1) : b = b' := by
  obtain ⟨⟨t1, w1⟩, h1⟩ := b
  obtain ⟨⟨t2, w2⟩, h2⟩ := b'
  simp only [ckey, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj] at hk
  obtain ⟨hg, e0, e1⟩ := hk
  have ht : t1 = t2 := by
    cases t1 <;> cases t2 <;> simp_all [cgrp, isRowTag]
    · omega
    · rename_i i j; exact Fin.ext (by omega)
  subst ht
  have hw : w1 = w2 := by
    funext i; fin_cases i
    · exact e0
    · exact e1
  subst hw
  rfl

/-- The row `T`. -/
noncomputable def tRow [Finite A] [Nonempty A] : B q A :=
  ⟨(.t, ![Classical.choose (Finite.exists_min (fun a : A => a)),
      Classical.choose (Finite.exists_min (fun a : A => a))]), by
    change tDom.Realize _
    rw [realize_tDom]
    exact ⟨rfl, Classical.choose_spec (Finite.exists_min (fun a : A => a))⟩⟩

theorem wf [Finite A] [Nonempty A] : Spec.WF q (B q A) := by
  constructor
  · intro x y h
    rw [cell_iff] at h
    rw [isRow_iff, isRow_iff]
    simp [h.1, h.2]
  · rintro x y ⟨hx, hy⟩
    rw [isRow_iff] at hx hy
    rw [cell_iff]
    exact ⟨hx, by simpa using hy⟩
  · intro x y h
    rw [one_iff] at h
    rw [cell_iff]
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, i, h2⟩ | ⟨h1, ⟨i, h2⟩, -⟩ <;> simp [h1, h2, isRowTag]
  · intro x y h
    rw [rowLt_iff] at h
    exact ⟨(isRow_iff x).mpr h.1, (isRow_iff y).mpr h.2.1⟩
  · intro x h
    rw [rowLt_iff] at h
    obtain ⟨-, -, h⟩ := h
    split_ifs at h <;> exact lt_irrefl _ h
  · rintro x y z ⟨h1, h2⟩
    rw [rowLt_iff] at h1 h2 ⊢
    refine ⟨h1.1, h2.2.1, ?_⟩
    have := h1.2.2
    have := h2.2.2
    split_ifs at * <;> order
  · rintro x y ⟨hx, hy⟩
    rw [isRow_iff] at hx hy
    simp only [rowLt_iff, hx, hy, true_and]
    rcases lt_trichotomy (rkey x.1) (rkey y.1) with h | h | h
    · split_ifs <;> simp [h, h.not_gt]
    · exact Or.inr (Or.inl (rkey_inj x y hx hy h))
    · split_ifs <;> simp [h, h.not_gt]
  · intro x y h
    rw [colLt_iff] at h
    rw [isRow_iff, isRow_iff]
    simp [h.1, h.2.1]
  · intro x h
    rw [colLt_iff] at h
    exact lt_irrefl _ h.2.2
  · rintro x y z ⟨h1, h2⟩
    rw [colLt_iff] at h1 h2 ⊢
    exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩
  · rintro x y ⟨hx, hy⟩
    rw [isRow_iff] at hx hy
    simp only [Bool.not_eq_true] at hx hy
    simp only [colLt_iff, hx, hy, true_and]
    rcases lt_trichotomy (ckey x.1) (ckey y.1) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (ckey_inj x y hx hy h))
    · exact Or.inr (Or.inr h)
  · intro _ _
    exact ⟨tRow, (isRow_iff _).mpr rfl⟩

end Thm16
