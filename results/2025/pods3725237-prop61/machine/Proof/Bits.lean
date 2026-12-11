import Mathlib

/-! # Little-endian bit lists -/

namespace Proof

/-- The value of a little-endian bit list. -/
def bval : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bval bs

/-- The `N` low bits of `a`, little-endian. -/
def addrBits (N a : ℕ) : List Bool := (List.range N).map a.testBit

@[simp] theorem length_addrBits (N a : ℕ) : (addrBits N a).length = N := by simp [addrBits]

theorem addrBits_succ (N a : ℕ) : addrBits (N + 1) a = a.testBit 0 :: addrBits N (a / 2) := by
  simp only [addrBits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp, Nat.testBit_succ]

theorem bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  induction l with
  | nil => simp [bval]
  | cons b l ih => simp only [bval, List.length_cons, pow_succ]; split <;> omega

theorem bval_addrBits (N a : ℕ) : bval (addrBits N a) = a % 2 ^ N := by
  induction N generalizing a with
  | zero => simp [addrBits, bval, Nat.mod_one]
  | succ N ih =>
    rw [addrBits_succ, bval, ih, Nat.testBit_zero, pow_succ]
    have h1 := Nat.mod_add_div a 2
    have h2 : a / 2 % 2 ^ N * 2 + a % 2 = a % (2 ^ N * 2) := by
      rw [Nat.mul_comm (2 ^ N) 2, Nat.mod_mul]
      ring
    have h3 : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : a % 2 = 1
    · simp [h]; omega
    · have : a % 2 = 0 := by omega
      simp [this]; omega

theorem addrBits_bval (l : List Bool) : addrBits l.length (bval l) = l := by
  induction l with
  | nil => simp [addrBits]
  | cons b l ih =>
    rw [List.length_cons, addrBits_succ, bval]
    have h1 : ((if b then 1 else 0) + 2 * bval l).testBit 0 = b := by
      cases b <;> simp [Nat.testBit_zero, Nat.add_mod]
    have h2 : ((if b then 1 else 0) + 2 * bval l) / 2 = bval l := by
      cases b <;> simp <;> omega
    rw [h1, h2, ih]

theorem addrBits_inj {N a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N)
    (h : addrBits N a = addrBits N b) : a = b := by
  have := congrArg bval h
  rwa [bval_addrBits, bval_addrBits, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem eq_addrBits_of_length {N : ℕ} {l : List Bool} (h : l.length = N) :
    l = addrBits N (bval l) := by
  subst h; exact (addrBits_bval l).symm

theorem bval_replicate_true (N : ℕ) : bval (List.replicate N true) = 2 ^ N - 1 := by
  induction N with
  | zero => simp [bval]
  | succ N ih =>
    rw [List.replicate_succ, bval, ih, pow_succ]
    have := Nat.one_le_two_pow (n := N)
    simp; omega

theorem bval_replicate_false (N : ℕ) : bval (List.replicate N false) = 0 := by
  induction N with
  | zero => simp [bval]
  | succ N ih => rw [List.replicate_succ, bval, ih]; simp

end Proof

namespace Proof

theorem mul_add_inj' {m i j s t : ℕ} (hi : i < m) (hj : j < m) (h : s * m + i = t * m + j) :
    s = t ∧ i = j := by
  rcases lt_trichotomy s t with hst | rfl | hst
  · exfalso
    have : (s + 1) * m ≤ t * m := Nat.mul_le_mul_right m hst
    nlinarith
  · exact ⟨rfl, by omega⟩
  · exfalso
    have : (t + 1) * m ≤ s * m := Nat.mul_le_mul_right m hst
    nlinarith

/-- Indexing into a flat map of blocks of constant length. -/
theorem getElem?_flatMap_const {α β : Type*} (f : α → List β) (m : ℕ) (l : List α)
    (hf : ∀ a ∈ l, (f a).length = m) (t c : ℕ) (hc : c < m) :
    (l.flatMap f)[t * m + c]? = (l[t]?).bind fun a => (f a)[c]? := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases t with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_left (by rw [hf a (by simp)]; exact hc)]
    | succ t =>
      rw [List.getElem?_append_right (by rw [hf a (by simp)]; nlinarith)]
      rw [hf a (by simp)]
      have : (t + 1) * m + c - m = t * m + c := by
        rw [Nat.add_mul, one_mul]; omega
      rw [this, ih (fun b hb => hf b (by simp [hb]))]
      simp

theorem length_flatMap_const {α β : Type*} (f : α → List β) (m : ℕ) (l : List α)
    (hf : ∀ a ∈ l, (f a).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hf a (by simp), ih (fun b hb => hf b (by simp [hb]))]
    simp [Nat.add_mul, Nat.add_comm]

end Proof
