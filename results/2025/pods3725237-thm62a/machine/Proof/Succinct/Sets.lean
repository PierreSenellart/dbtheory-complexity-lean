import Proof.Succinct.Word

/-!
# Letter sets and binary counters
-/

namespace Proof

/-! ### Incrementing a binary number -/

theorem testBit_succ_of_all {a i : ℕ} (h : ∀ j < i, a.testBit j = true) :
    (a + 1).testBit i = !a.testBit i := by
  induction i generalizing a with
  | zero =>
    simp only [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
    · have : (a + 1) % 2 = 1 := by omega
      simp [h0, this]
    · have : (a + 1) % 2 = 0 := by omega
      simp [h0, this]
  | succ i ih =>
    have h0 := h 0 (by omega)
    simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
    have e : (a + 1) / 2 = a / 2 + 1 := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, e]
    apply ih
    intro j hj
    rw [← Nat.testBit_succ]
    exact h (j + 1) (by omega)

theorem testBit_succ_of_exists {a i : ℕ} (h : ∃ j < i, a.testBit j = false) :
    (a + 1).testBit i = a.testBit i := by
  induction i generalizing a with
  | zero => obtain ⟨j, hj, -⟩ := h; omega
  | succ i ih =>
    obtain ⟨j, hj, hj'⟩ := h
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
    · -- `a` is even: no carry at all
      have e : (a + 1) / 2 = a / 2 := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, e]
    · have e : (a + 1) / 2 = a / 2 + 1 := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, e]
      apply ih
      cases j with
      | zero => simp [Nat.testBit_zero, h0] at hj'
      | succ j => exact ⟨j, by omega, by rw [Nat.testBit_succ] at hj'; exact hj'⟩

namespace Sys

variable (S : Sys)

open Sym

theorem mem_bitsL {x : Sym S.C} : x ∈ S.bitsL ↔ ∃ j < S.m, ∃ b, x = .bit j b := by
  simp only [bitsL, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨j, hj, rfl | rfl⟩
    · exact ⟨j, hj, false, rfl⟩
    · exact ⟨j, hj, true, rfl⟩
  · rintro ⟨j, hj, b, rfl⟩
    exact ⟨j, hj, by cases b <;> simp⟩

theorem bit_mem_bitsL {j : ℕ} {b : Bool} (h : j < S.m) : (Sym.bit j b : Sym S.C) ∈ S.bitsL :=
  (S.mem_bitsL).2 ⟨j, h, b, rfl⟩

theorem isBit_of_mem_bitsL {x : Sym S.C} (h : x ∈ S.bitsL) : IsBit x := by
  obtain ⟨j, -, b, rfl⟩ := (S.mem_bitsL).1 h; trivial

theorem bitsOf_subset_bitsL (a : ℕ) : ∀ x ∈ S.bitsOf a, x ∈ S.bitsL := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := (S.mem_bitsOf).1 hx
  exact S.bit_mem_bitsL hj

theorem mem_cellsL {x : Sym S.C} : x ∈ S.cellsL ↔ ∃ c ∈ S.cells, x = .cell c := by
  simp [cellsL, eq_comm]

theorem mem_alph {x : Sym S.C} : x ∈ S.alph ↔
    x = .start ∨ x = .stop ∨ x = .sep ∨ (∃ j < S.m, ∃ b, x = .bit j b) ∨
      (∃ j < S.m, x = .dollar j) ∨ ∃ c ∈ S.cells, x = .cell c := by
  simp only [alph, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_bitsL,
    mem_cellsL, dollarsL, List.mem_map, List.mem_range]
  constructor <;> intro h <;> aesop

theorem mem_notIn {l : List (Sym S.C)} {x : Sym S.C} : x ∈ S.notIn l ↔ x ∈ S.alph ∧ x ∉ l := by
  simp [notIn]

theorem mem_onesL {x : Sym S.C} : x ∈ S.onesL ↔ ∃ j < S.m, x = .bit j true := by
  simp [onesL, eq_comm]

theorem mem_zerosL {x : Sym S.C} : x ∈ S.zerosL ↔ ∃ j < S.m, x = .bit j false := by
  simp [zerosL, eq_comm]

theorem mem_bitPair {j : ℕ} {x : Sym S.C} : x ∈ S.bitPair j ↔ ∃ b, x = .bit j b := by
  simp only [bitPair, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩; cases b <;> simp

theorem mem_nonSep {x : Sym S.C} : x ∈ S.nonSep ↔ x ∈ S.alph ∧ x ≠ .sep := by
  simp [nonSep, notIn]

end Sys

end Proof
