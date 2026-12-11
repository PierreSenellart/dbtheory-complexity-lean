import Proof.Bits

/-! # Incrementing little-endian bit lists -/

namespace Proof

/-- Add one, modulo `2 ^ length`. -/
def incBits : List Bool → List Bool
  | [] => []
  | false :: r => true :: r
  | true :: r => false :: incBits r

@[simp] theorem length_incBits (a : List Bool) : (incBits a).length = a.length := by
  induction a with
  | nil => rfl
  | cons b r ih => cases b <;> simp [incBits, ih]

theorem bval_incBits (a : List Bool) : bval (incBits a) = (bval a + 1) % 2 ^ a.length := by
  induction a with
  | nil => simp [incBits, bval]
  | cons b r ih =>
    have hlt := bval_lt r
    cases b
    · simp only [incBits, bval, List.length_cons, pow_succ]
      simp
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [incBits, bval, ih, List.length_cons, pow_succ]
      simp
      rw [show 1 + 2 * bval r + 1 = 2 * (bval r + 1) by ring, Nat.mul_comm (2 ^ r.length) 2,
        Nat.mul_mod_mul_left]

theorem bval_inj {a b : List Bool} (hl : a.length = b.length) (h : bval a = bval b) : a = b := by
  rw [← addrBits_bval a, ← addrBits_bval b, hl, h]

theorem getElem?_incBits (a : List Bool) (i : ℕ) :
    (incBits a)[i]? = a[i]?.map (fun x => xor x ((a.take i).all id)) := by
  induction a generalizing i with
  | nil => simp [incBits]
  | cons b r ih =>
    cases b <;> cases i with
    | zero => simp [incBits]
    | succ i => simp [incBits, ih]

theorem all_take_iff (a : List Bool) (i : ℕ) (hi : i ≤ a.length) :
    (a.take i).all id = true ↔ ∀ l < i, a[l]? = some true := by
  rw [List.all_eq_true]
  constructor
  · intro h l hl
    have hl' : l < a.length := by omega
    have := h a[l] (by rw [List.mem_take_iff_getElem]; exact ⟨l, by simp; omega, rfl⟩)
    simp at this
    simp [List.getElem?_eq_getElem hl', this]
  · intro h x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_take_iff_getElem.1 hx
    have := h l (by simp at hl; omega)
    rw [List.getElem?_eq_getElem (by simp at hl; omega)] at this
    simpa using this

/-- The increment errors at a position. -/
theorem inc_error_iff (N : ℕ) (a1 a2 : List Bool) (h1 : a1.length = N) (h2 : a2.length = N) :
    bval a2 ≠ (bval a1 + 1) % 2 ^ N ↔
      ∃ i < N, ∃ b, ((∀ l < i, a1[l]? = some true) ∧ a1[i]? = some b ∧ a2[i]? = some b) ∨
        (∃ l < i, a1[l]? = some false ∧ a1[i]? = some b ∧ a2[i]? = some (!b)) := by
  have key : (bval a1 + 1) % 2 ^ N = bval (incBits a1) := by rw [bval_incBits, h1]
  rw [key]
  have hl : a2.length = (incBits a1).length := by simp [h1, h2]
  constructor
  · intro hne
    have hne' : a2 ≠ incBits a1 := fun h => hne (by rw [h])
    obtain ⟨i, hi⟩ : ∃ i, a2[i]? ≠ (incBits a1)[i]? := by
      by_contra hall
      push Not at hall
      exact hne' (List.ext_getElem? hall)
    have hiN : i < N := by
      by_contra hge
      apply hi
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    rw [getElem?_incBits] at hi
    refine ⟨i, hiN, a1[i]'(by omega), ?_⟩
    rw [List.getElem?_eq_getElem (by omega : i < a1.length)] at hi ⊢
    rw [List.getElem?_eq_getElem (by omega : i < a2.length)] at hi ⊢
    by_cases hc : (a1.take i).all id = true
    · left
      refine ⟨(all_take_iff a1 i (by omega)).1 hc, rfl, ?_⟩
      simp only [hc, Option.map_some, ne_eq, Option.some.injEq] at hi
      cases h : a1[i] <;> cases h' : a2[i] <;> simp_all
    · right
      rw [all_take_iff a1 i (by omega)] at hc
      push Not at hc
      obtain ⟨l, hl, hl'⟩ := hc
      have hl'' : a1[l]? = some false := by
        rw [List.getElem?_eq_getElem (by omega)] at hl' ⊢
        simpa using hl'
      refine ⟨l, hl, hl'', rfl, ?_⟩
      have hc' : (a1.take i).all id = false := by
        by_contra hh
        simp only [Bool.not_eq_false] at hh
        have := (all_take_iff a1 i (by omega)).1 hh l hl
        rw [hl''] at this; cases this
      simp only [hc', Option.map_some, ne_eq, Option.some.injEq] at hi
      cases h : a1[i] <;> cases h' : a2[i] <;> simp_all
  · rintro ⟨i, hi, b, hcase⟩ heq
    have := congrArg (·[i]?) (bval_inj hl heq)
    simp only [getElem?_incBits] at this
    rcases hcase with ⟨hall, ha1, ha2⟩ | ⟨l, hl, hl', ha1, ha2⟩
    · rw [ha1, ha2, (all_take_iff a1 i (by omega)).2 hall] at this
      cases b <;> simp at this
    · have hc' : (a1.take i).all id = false := by
        by_contra hh
        simp only [Bool.not_eq_false] at hh
        have := (all_take_iff a1 i (by omega)).1 hh l hl
        rw [hl'] at this; cases this
      rw [ha1, ha2, hc'] at this
      cases b <;> simp at this

end Proof
