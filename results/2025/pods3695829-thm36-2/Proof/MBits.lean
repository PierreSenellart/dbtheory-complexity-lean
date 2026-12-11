import DescriptiveComplexity.Numbers.BinEnum
import Mathlib

open DescriptiveComplexity
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {A : Type} {Le : A → A → Prop} {Posn : A → Prop}

/-- The positions, linearly ordered by `Le`. -/
structure PosOrd (Le : A → A → Prop) (Posn : A → Prop) : Prop where
  refl : ∀ x, Posn x → Le x x
  trans : ∀ x y z, Le x y → Le y z → Le x z
  antisymm : ∀ x y, Le x y → Le y x → x = y
  total : ∀ x y, Posn x → Posn y → Le x y ∨ Le y x

theorem exists_binEnum [Finite A] (h : PosOrd Le Posn) :
    ∃ N, ∃ e : Fin N → A, BinEnum Le Posn e := by
  let P := {x : A // Posn x}
  have hlin : IsLinOrd (fun a b : P => Le a.1 b.1) :=
    ⟨fun a => h.refl _ a.2, fun a b c => h.trans _ _ _, fun a b h1 h2 => Subtype.ext (h.antisymm _ _ h1 h2),
      fun a b => h.total _ _ a.2 b.2⟩
  letI : LinearOrder P := hlin.toLinearOrder
  haveI : Fintype P := Fintype.ofFinite P
  let iso := monoEquivOfFin P (k := Fintype.card P) rfl
  refine ⟨Fintype.card P, fun i => (iso i).1, ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    exact iso.injective (Subtype.ext hij)
  · intro x
    constructor
    · intro hx
      exact ⟨iso.symm ⟨x, hx⟩, by simp⟩
    · rintro ⟨p, rfl⟩
      exact (iso p).2
  · intro p p'
    exact iso.le_iff_le

variable {N : ℕ} {e : Fin N → A}

theorem binNum_eq_sum' (h : BinEnum Le Posn e) (b : A → Prop) :
    binNum Le Posn b = ∑ i ∈ (Finset.univ.filter fun p : Fin N => b (e p)).map Fin.valEmbedding,
      2 ^ i := by
  rw [h.binNum_eq_sum, Finset.sum_map, Finset.sum_filter]
  rfl

/-- The bits of a decoded number. -/
theorem bit_iff_testBit (h : BinEnum Le Posn e) (b : A → Prop) (i : Fin N) :
    b (e i) ↔ (binNum Le Posn b).testBit i := by
  rw [binNum_eq_sum' h, ← Nat.mem_bitIndices, ← List.mem_toFinset,
    Finset.toFinset_bitIndices_sum_two_pow]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · intro hb; exact ⟨i, hb, rfl⟩
  · rintro ⟨a, hb, ha⟩
    have : a = i := Fin.ext ha
    subst this; exact hb

theorem binNum_lt (h : BinEnum Le Posn e) (b : A → Prop) : binNum Le Posn b < 2 ^ N := by
  rw [binNum_eq_sum' h]
  exact Nat.geomSum_lt le_rfl (by simp)

theorem binNum_pos (h : BinEnum Le Posn e) {b : A → Prop} {x : A} (hx : Posn x) (hb : b x) :
    0 < binNum Le Posn b := by
  obtain ⟨p, rfl⟩ := (h.posn_iff x).mp hx
  rw [binNum_eq_sum' h]
  refine lt_of_lt_of_le (by positivity : 0 < 2 ^ (p : ℕ)) (Finset.single_le_sum (f := fun i => 2 ^ i)
    (fun _ _ => Nat.zero_le _) ?_)
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨p, hb, rfl⟩

theorem binNum_eq_zero (h : BinEnum Le Posn e) {b : A → Prop} (h0 : binNum Le Posn b = 0) :
    ∀ x, Posn x → ¬ b x := fun x hx hb => by
  have := binNum_pos h hx hb; omega

/-- Two sets of positions with the same value agree on the positions. -/
theorem bits_eq (h : BinEnum Le Posn e) {b b' : A → Prop}
    (hv : binNum Le Posn b = binNum Le Posn b') : ∀ x, Posn x → (b x ↔ b' x) := by
  intro x hx
  obtain ⟨p, rfl⟩ := (h.posn_iff x).mp hx
  rw [bit_iff_testBit h b p, bit_iff_testBit h b' p, hv]

/-- The bits of a predecessor. -/
theorem testBit_pred : ∀ (i w : ℕ), 0 < w →
    ((w - 1).testBit i = true ↔ (w.testBit i = true ↔ ∃ k < i, w.testBit k = true))
  | 0, w, hw => by
    simp only [Nat.testBit_zero, decide_eq_true_eq, not_lt_zero, false_and, exists_false,
      iff_false]
    omega
  | i + 1, w, hw => by
    rw [Nat.testBit_succ, Nat.testBit_succ]
    rcases Nat.even_or_odd w with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- even
      have hm0 : 0 < m := by omega
      have h1 : (w - 1) / 2 = m - 1 := by omega
      have h2 : w / 2 = m := by omega
      rw [h1, h2, testBit_pred i m hm0]
      constructor
      · rintro h
        refine ⟨fun h' => ?_, fun ⟨k, hk, hk'⟩ => ?_⟩
        · obtain ⟨k, hk, hk'⟩ := h.mp h'
          exact ⟨k + 1, by omega, by rw [Nat.testBit_succ, h2]; exact hk'⟩
        · rcases k with _ | k
          · simp [Nat.testBit_zero] at hk'; omega
          · rw [Nat.testBit_succ, h2] at hk'
            exact h.mpr ⟨k, by omega, hk'⟩
      · rintro h
        refine ⟨fun h' => ?_, fun ⟨k, hk, hk'⟩ => ?_⟩
        · obtain ⟨k, hk, hk'⟩ := h.mp h'
          rcases k with _ | k
          · simp [Nat.testBit_zero] at hk'; omega
          · rw [Nat.testBit_succ, h2] at hk'
            exact ⟨k, by omega, hk'⟩
        · exact h.mpr ⟨k + 1, by omega, by rw [Nat.testBit_succ, h2]; exact hk'⟩
    · -- odd
      have h1 : (w - 1) / 2 = m := by omega
      have h2 : w / 2 = m := by omega
      rw [h1, h2]
      have : ∃ k < i + 1, w.testBit k = true := ⟨0, by omega, by simp [Nat.testBit_zero]; omega⟩
      rw [iff_true_right this]

/-- The decrement of a counter, bit by bit. -/
def Dec (Le : A → A → Prop) (Posn b : A → Prop) (x : A) : Prop :=
  Posn x ∧ (b x ↔ ∃ z, Posn z ∧ Le z x ∧ z ≠ x ∧ b z)

theorem binNum_dec [Finite A] (h : BinEnum Le Posn e) {b : A → Prop}
    (hpos : 0 < binNum Le Posn b) : binNum Le Posn (Dec Le Posn b) = binNum Le Posn b - 1 := by
  refine h.binNum_eq_of_testBit _ (by have := binNum_lt h b; omega) _ fun i => ?_
  rw [testBit_pred i _ hpos, ← bit_iff_testBit h b i]
  have hex : (∃ z, Posn z ∧ Le z (e i) ∧ z ≠ e i ∧ b z) ↔
      ∃ k < (i : ℕ), (binNum Le Posn b).testBit k = true := by
    constructor
    · rintro ⟨z, hz, hle, hne, hbz⟩
      obtain ⟨k, rfl⟩ := (h.posn_iff z).mp hz
      refine ⟨k, ?_, (bit_iff_testBit h b k).mp hbz⟩
      have := (h.le_iff k i).mp hle
      have hne' : k ≠ i := fun he => hne (by rw [he])
      exact lt_of_le_of_ne this (Fin.val_ne_of_ne hne')
    · rintro ⟨k, hk, hbk⟩
      have hkN : k < N := lt_trans hk i.2
      refine ⟨e ⟨k, hkN⟩, (h.posn_iff _).mpr ⟨_, rfl⟩, (h.le_iff _ _).mpr (by
        rw [Fin.le_def]; simp only; omega), fun he => ?_, (bit_iff_testBit h b _).mpr hbk⟩
      have := h.injective he
      simp only [Fin.ext_iff] at this; omega
  simp only [Dec, hex]
  exact ⟨fun h' => h'.2, fun h' => ⟨(h.posn_iff _).mpr ⟨i, rfl⟩, h'⟩⟩

end Mem
