import Proof.Words

/-!
# Addresses as binary numbers

The cell `k` of a row carries the binary digits of `k`, the first digit of `ds` being the
most significant one.
-/

namespace VM

theorem testBit_succ_eq : ∀ (p k : ℕ),
    (k + 1).testBit p = xor (k.testBit p) (decide (∀ q < p, k.testBit q = true))
  | 0, k => by
    simp only [Nat.testBit_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, decide_true,
      Bool.xor_true]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [h, this]
  | p + 1, k => by
    rw [Nat.testBit_succ, Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have e : (k + 1) / 2 = k / 2 := by omega
      rw [e]
      have : ¬ ∀ q < p + 1, k.testBit q = true := by
        intro hall
        have := hall 0 (by omega)
        simp [Nat.testBit_zero, h] at this
      rw [decide_eq_false this, Bool.xor_false]
    · have e : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [e, testBit_succ_eq p (k / 2)]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro hall q hq
        rcases q with _ | q
        · simp [Nat.testBit_zero, h]
        · rw [Nat.testBit_succ]; exact hall q (by omega)
      · intro hall q hq
        have := hall (q + 1) (by omega)
        rwa [Nat.testBit_succ] at this

variable {A : Type} (ds : List A)

open Classical

/-- The address of the cell `k`: the digit `ds[i]` carries the bit of weight
`2 ^ (|ds| - 1 - i)` of `k`. -/
noncomputable def addr (k : ℕ) (d : A) : Bool :=
  decide (∃ i, ds[i]? = some d ∧ k.testBit (ds.length - 1 - i) = true)

theorem addr_get (hnd : ds.Nodup) (k : ℕ) {i : ℕ} (hi : i < ds.length) :
    addr ds k ds[i] = k.testBit (ds.length - 1 - i) := by
  unfold addr
  by_cases hb : k.testBit (ds.length - 1 - i) = true
  · rw [hb]; simp only [decide_eq_true_eq]
    exact ⟨i, by simp [hi], hb⟩
  · rw [Bool.not_eq_true] at hb
    rw [hb]
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro j hj hbj
    have hj' : j < ds.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    have : ds[j] = ds[i] := by rw [List.getElem?_eq_getElem hj'] at hj; exact Option.some.inj hj
    have := (List.Nodup.getElem_inj_iff hnd).mp this
    subst this
    rw [hb] at hbj; cases hbj

/-- `e` comes after `d` in `ds`. -/
def After (d e : A) : Prop := ∃ i j : ℕ, i < j ∧ ds[i]? = some d ∧ ds[j]? = some e

/-- Every digit after `d` carries a one: the carry into `d` of an increment. -/
def Flag (α : A → Bool) (d : A) : Prop := ∀ e, After ds d e → α e = true

/-- Two addresses agree on the digits. -/
def AEq (α β : A → Bool) : Prop := ∀ d ∈ ds, α d = β d

/-- The address is all ones. -/
def AllOnes (α : A → Bool) : Prop := ∀ d ∈ ds, α d = true

/-- The address is zero. -/
def AllZero (α : A → Bool) : Prop := ∀ d ∈ ds, α d = false

/-- `β` is the successor of `α`. -/
def Incr (α β : A → Bool) : Prop := ∀ d ∈ ds, β d = xor (α d) (decide (Flag ds α d))

theorem flag_congr {α β : A → Bool} (h : AEq ds α β) (d : A) : Flag ds α d ↔ Flag ds β d := by
  have hmem : ∀ e, After ds d e → e ∈ ds := by
    rintro e ⟨i, j, -, -, hj⟩; exact List.mem_of_getElem? hj
  exact ⟨fun hf e he => (h e (hmem e he)).symm.trans (hf e he),
    fun hf e he => (h e (hmem e he)).trans (hf e he)⟩

theorem addr_succ (hnd : ds.Nodup) (k : ℕ) {d : A} (hd : d ∈ ds) :
    addr ds (k + 1) d = xor (addr ds k d) (decide (Flag ds (addr ds k) d)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [addr_get ds hnd _ hi, addr_get ds hnd _ hi, testBit_succ_eq]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro hall e ⟨i', j, hij, hi', hj⟩
    have hj' : j < ds.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    have hii : i' = i := by
      have hi'' : i' < ds.length := by omega
      rw [List.getElem?_eq_getElem hi''] at hi'
      exact (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj hi')
    subst hii
    rw [List.getElem?_eq_getElem hj'] at hj
    rw [← Option.some.inj hj, addr_get ds hnd _ hj']
    exact hall _ (by omega)
  · intro hf q hq
    have hj : ds.length - 1 - q < ds.length := by omega
    have := hf ds[ds.length - 1 - q] ⟨i, ds.length - 1 - q, by omega, by simp [hi], by simp [hj]⟩
    rw [addr_get ds hnd _ hj] at this
    have e : ds.length - 1 - (ds.length - 1 - q) = q := by omega
    rwa [e] at this

theorem addr_testBit (hnd : ds.Nodup) (k : ℕ) {p : ℕ} (hp : p < ds.length) :
    k.testBit p = addr ds k ds[ds.length - 1 - p] := by
  rw [addr_get ds hnd _ (by omega)]
  congr 1; omega

theorem addr_inj (hnd : ds.Nodup) {k k' : ℕ} (hk : k < 2 ^ ds.length) (hk' : k' < 2 ^ ds.length)
    (h : AEq ds (addr ds k) (addr ds k')) : k = k' := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < ds.length
  · rw [addr_testBit ds hnd k hp, addr_testBit ds hnd k' hp]
    exact h _ (List.getElem_mem _)
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hk' (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem addr_zero_allZero : AllZero ds (addr ds 0) := by
  intro d _
  simp [addr]

theorem addr_allOnes (hnd : ds.Nodup) : AllOnes ds (addr ds (2 ^ ds.length - 1)) := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [addr_get ds hnd _ hi, Nat.testBit_two_pow_sub_one]
  simp; omega

theorem allOnes_iff (hnd : ds.Nodup) {k : ℕ} (hk : k < 2 ^ ds.length) :
    AllOnes ds (addr ds k) ↔ k = 2 ^ ds.length - 1 := by
  constructor
  · intro h
    exact addr_inj ds hnd hk (by have := Nat.one_le_two_pow (n := ds.length); omega)
      fun d hd => (h d hd).trans (addr_allOnes ds hnd d hd).symm
  · rintro rfl; exact addr_allOnes ds hnd

theorem allZero_iff (hnd : ds.Nodup) {k : ℕ} (hk : k < 2 ^ ds.length) :
    AllZero ds (addr ds k) ↔ k = 0 := by
  constructor
  · intro h
    exact addr_inj ds hnd hk (by positivity)
      fun d hd => (h d hd).trans (addr_zero_allZero ds d hd).symm
  · rintro rfl; exact addr_zero_allZero ds

/-- **A valid row is the row of all addresses in order**: it starts at zero, increments
from cell to cell without overflowing, and ends with all ones. -/
theorem row_addr (hnd : ds.Nodup) (cs : List (Cell A)) (hne : cs ≠ [])
    (h0 : AllZero ds (cs[0]'(List.length_pos_iff.mpr hne)).1)
    (hinc : ∀ k (h : k + 1 < cs.length), ¬AllOnes ds (cs[k]'(by omega)).1 ∧
      Incr ds (cs[k]'(by omega)).1 (cs[k + 1]'h).1)
    (hlast : AllOnes ds (cs.getLast hne).1) :
    cs.length = 2 ^ ds.length ∧ ∀ k (h : k < cs.length), AEq ds (cs[k]'h).1 (addr ds k) := by
  have key : ∀ k (h : k < cs.length), k < 2 ^ ds.length ∧ AEq ds (cs[k]'h).1 (addr ds k) := by
    intro k
    induction k with
    | zero =>
      intro h
      exact ⟨by positivity, fun d hd => (h0 d hd).trans (addr_zero_allZero ds d hd).symm⟩
    | succ k ih =>
      intro h
      obtain ⟨hk, heq⟩ := ih (by omega)
      obtain ⟨hno, hincr⟩ := hinc k h
      have hk1 : k ≠ 2 ^ ds.length - 1 := by
        intro hc
        apply hno
        intro d hd
        rw [heq d hd, hc]
        exact addr_allOnes ds hnd d hd
      refine ⟨by omega, fun d hd => ?_⟩
      rw [hincr d hd, heq d hd, addr_succ ds hnd k hd]
      congr 2
      exact propext (flag_congr ds heq d)
  have hlen := List.length_pos_iff.mpr hne
  obtain ⟨hk, heq⟩ := key (cs.length - 1) (by omega)
  have : cs.length - 1 = 2 ^ ds.length - 1 := by
    rw [← allOnes_iff ds hnd hk]
    intro d hd
    rw [← heq d hd]
    have := hlast d hd
    rwa [List.getLast_eq_getElem] at this
  refine ⟨?_, fun k h => (key k h).2⟩
  have := Nat.one_le_two_pow (n := ds.length)
  omega

end VM
