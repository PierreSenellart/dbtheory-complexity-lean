import Mathlib
import Problem

/-!
# The diversity function

The ultrametric is `u(a, b) = 2 ^ size (a xor b) - 1`: two numbers are at distance
`< 2 ^ h` iff they agree on all bits of index `≥ h`.  For a finite set `S`, `bc S h` is the
number of blocks of `S` at level `h` (the number of distinct values `x >>> h`).

For `|S| ≥ 3`, `δ(S) = Pw S + [β S]`, where `Pw` is a weighted sum of the block counts
(strictly monotone, always even) and `β` is a Boolean invariant computed from the
"nodes" and "covered nodes" of each level.
-/

namespace Proof

open Problem

/-- The integer distance. -/
def ud (a b : ℕ) : ℕ := 2 ^ Nat.size (a ^^^ b) - 1

theorem shr_eq_iff (x y h : ℕ) : x >>> h = y >>> h ↔ Nat.size (x ^^^ y) ≤ h := by
  rw [Nat.size_le, ← Nat.xor_eq_zero_iff, ← Nat.shiftRight_xor_distrib,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  constructor
  · rintro (h1 | h1)
    · exact absurd h1 (by positivity)
    · exact h1
  · exact fun h1 => Or.inr h1

theorem ud_le_iff (a b c d : ℕ) : ud a b ≤ ud c d ↔ Nat.size (a ^^^ b) ≤ Nat.size (c ^^^ d) := by
  unfold ud
  have h1 : 1 ≤ 2 ^ Nat.size (a ^^^ b) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ Nat.size (c ^^^ d) := Nat.one_le_two_pow
  rw [Nat.sub_le_sub_iff_right h2, Nat.pow_le_pow_iff_right (by norm_num)]

theorem ud_comm (a b : ℕ) : ud a b = ud b a := by
  unfold ud; rw [Nat.xor_comm]

theorem ud_eq_zero (a b : ℕ) : ud a b = 0 ↔ a = b := by
  unfold ud
  have : 1 ≤ 2 ^ Nat.size (a ^^^ b) := Nat.one_le_two_pow
  constructor
  · intro h
    have h2 : 2 ^ Nat.size (a ^^^ b) = 1 := by omega
    rw [Nat.pow_eq_one] at h2
    rcases h2 with h2 | h2
    · norm_num at h2
    · rwa [Nat.size_eq_zero, Nat.xor_eq_zero_iff] at h2
  · rintro rfl
    simp

theorem ud_ultra (a b c : ℕ) : ud a c ≤ max (ud a b) (ud b c) := by
  rcases le_total (ud a b) (ud b c) with h | h
  · rw [max_eq_right h, ud_le_iff]
    rw [ud_le_iff] at h
    rw [← shr_eq_iff]
    have e1 := (shr_eq_iff a b _).mpr h
    have e2 := (shr_eq_iff b c _).mpr le_rfl
    rw [e1, e2]
  · rw [max_eq_left h, ud_le_iff]
    rw [ud_le_iff] at h
    rw [← shr_eq_iff]
    have e1 := (shr_eq_iff b c _).mpr h
    have e2 := (shr_eq_iff a b _).mpr le_rfl
    rw [e2, e1]

/-- The ultrametric, in `ℚ≥0`. -/
noncomputable def u (a b : ℕ) : ℚ≥0 := (ud a b : ℚ≥0)

theorem u_ultrametric : IsUltrametric u := by
  refine ⟨⟨fun a b => ?_, fun a b => ?_, fun a b c => ?_⟩, fun a b c => ?_⟩
  · simp [u, ud_eq_zero]
  · simp [u, ud_comm]
  · have := ud_ultra a b c
    simp only [u]
    exact_mod_cast le_trans this (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  · have := ud_ultra a b c
    simp only [u]
    exact_mod_cast this

/-! ### Block counts -/

/-- Number of blocks of `S` at level `h`. -/
def bc (S : Finset ℕ) (h : ℕ) : ℕ := (S.image (· >>> h)).card

/-- Weights. -/
def wt (h : ℕ) : ℕ := if h ≤ 1 then 2 else 2 ^ (h - 1)

/-- A bound beyond which nothing happens. -/
def bnd (S : Finset ℕ) : ℕ := S.sup Nat.size + 1

/-- The potential. -/
def Pw (S : Finset ℕ) : ℕ := ∑ h ∈ Finset.Ico 1 (bnd S), wt h * (bc S h - 1)

/-- Number of nodes (splitting blocks) at bit `j`. -/
def nodes (S : Finset ℕ) (j : ℕ) : ℕ := bc S j - bc S (j + 1)

/-- The predicate selecting the elements of the covered nodes at bit `j`. -/
def covP (S : Finset ℕ) (j : ℕ) (x : ℕ) : Prop :=
  (∃ y ∈ S, y >>> (j + 1) = x >>> (j + 1) ∧ y >>> j ≠ x >>> j) ∧
    (∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y >>> 1 = z >>> 1 ∧ y >>> (j + 1) = x >>> (j + 1))

open Classical in
/-- Number of covered nodes at bit `j`. -/
noncomputable def cov (S : Finset ℕ) (j : ℕ) : ℕ :=
  ((S.filter (covP S j)).image (· >>> (j + 1))).card

/-- State of the automaton computing `β`. -/
structure BSt where
  started : Bool
  cnt : ℕ
  ok : Bool
deriving DecidableEq

/-- One step of the automaton, at bit `j`, given whether there is a node and the number
of covered nodes. -/
def bstep (o : Bool) (c : ℕ) (j : ℕ) (s : BSt) : BSt :=
  if j % 4 = 1 then
    (if o then ⟨true, 0, s.ok && (!s.started || s.cnt == 1)⟩ else s)
  else if j % 4 = 2 then
    (if 0 < c then ⟨s.started, min 2 (s.cnt + c), s.ok && s.started⟩ else s)
  else s

/-- Initial state. -/
def binit : BSt := ⟨false, 0, true⟩

/-- Final test. -/
def bfin (s : BSt) : Bool := s.ok && (!s.started || s.cnt == 1)

/-- The automaton run on the levels `0, …, N - 1`. -/
noncomputable def bfold (S : Finset ℕ) (N : ℕ) : BSt :=
  (List.range N).foldl (fun s j => bstep (decide (0 < nodes S j)) (cov S j) j s) binit

/-- The bonus. -/
noncomputable def β (S : Finset ℕ) : Bool := bfin (bfold S (bnd S))

/-- The diversity function. -/
noncomputable def δ (S : Finset ℕ) : ℚ≥0 :=
  if h : S.card = 2 then
    (ud (S.min' (Finset.card_pos.mp (by omega))) (S.max' (Finset.card_pos.mp (by omega))) : ℚ≥0)
  else if S.card ≤ 1 then 0
  else ((Pw S + if β S then 1 else 0 : ℕ) : ℚ≥0)

end Proof
