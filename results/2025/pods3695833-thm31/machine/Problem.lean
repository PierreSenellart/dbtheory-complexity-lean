import Mathlib

/-!
# Decision variant of `DiversityComputation[δ_W]` (Weitzman diversity)

Input: a nonempty finite set `S`, a metric `d` on `S` with values in `ℚ≥0`
(given as a look-up table), and a rational threshold `th`.
Question: is `δ_W(S) ≥ th`, where `δ_W` is the Weitzman diversity function
extending `d`?
-/

namespace Problem

/-- An instance. The set `S` is `{0, …, n-1}` where `n = table.length`.
`table` is the distance look-up table: entry `j` of row `i` is the pair
`(p, q)` standing for the non-negative rational `d(i, j) = p / q`.
The threshold is `thNum / thDen`. -/
structure Instance where
  table : List (List (ℕ × ℕ))
  thNum : ℤ
  thDen : ℕ
  deriving DecidableEq, Repr

/-- Number of elements of `S`. -/
def Instance.card (I : Instance) : ℕ := I.table.length

/-- The raw table entry for the pair `(i, j)` (defaulting to `(0, 1)` outside
the table). -/
def Instance.entry (I : Instance) (i j : ℕ) : ℕ × ℕ :=
  (I.table.getD i []).getD j (0, 1)

/-- The distance `d(i, j)` encoded by the table, as a rational number. -/
def Instance.dist (I : Instance) (i j : Fin I.card) : ℚ :=
  ((I.entry i j).1 : ℚ) / ((I.entry i j).2 : ℚ)

/-- The threshold `th` as a rational number. -/
def Instance.th (I : Instance) : ℚ := (I.thNum : ℚ) / (I.thDen : ℚ)

/-- The instance is well formed: `S` is nonempty, the table is an `n × n`
table, and all denominators (of distances and of the threshold) are
positive. -/
def Instance.WellFormed (I : Instance) : Prop :=
  0 < I.card ∧
  (∀ row ∈ I.table, row.length = I.card) ∧
  (∀ row ∈ I.table, ∀ e ∈ row, 0 < e.2) ∧
  0 < I.thDen

/-- `d` is a metric on `Fin n` with values in `ℚ≥0` (paper, Section 2):
non-negative, `d(a, b) = 0 ↔ a = b`, symmetric, triangle inequality. -/
def IsMetric {n : ℕ} (d : Fin n → Fin n → ℚ) : Prop :=
  (∀ a b, 0 ≤ d a b) ∧
  (∀ a b, d a b = 0 ↔ a = b) ∧
  (∀ a b, d a b = d b a) ∧
  (∀ a b c, d a c ≤ d a b + d b c)

/-- The Weitzman diversity function (paper, Equation (1)):
`δ_W(S) = max_{a ∈ S} (δ_W(S ∖ {a}) + d(a, S ∖ {a}))`, with
`d(a, T) = min_{b ∈ T} d(a, b)` and base case `δ_W({a}) = 0`.
(The value on `∅` is set to `0`; it is never used for a nonempty input.) -/
def weitzman {n : ℕ} (d : Fin n → Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  if h : 2 ≤ S.card then
    S.attach.sup'
      (by
        rw [Finset.attach_nonempty_iff, ← Finset.card_pos]
        omega)
      (fun a =>
        weitzman d (S.erase a.1) +
          (S.erase a.1).inf'
            (by
              rw [← Finset.card_pos, Finset.card_erase_of_mem a.2]
              omega)
            (d a.1))
  else 0
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem a.2

/-- Size of an instance: the number `n` of elements plus the binary lengths
of all numerators and denominators in the distance table and of the
threshold (one extra unit per number accounts for separators). -/
def size (I : Instance) : ℕ :=
  I.card +
  (I.table.map (fun row =>
      (row.map (fun e => Nat.size e.1 + Nat.size e.2 + 2)).sum)).sum +
  Nat.size I.thNum.natAbs + Nat.size I.thDen + 2

/-- Yes-instances: the input is well formed, the table encodes a metric on
`S`, and the Weitzman diversity of `S` is at least the threshold. -/
def IsYes (I : Instance) : Prop :=
  I.WellFormed ∧
  IsMetric I.dist ∧
  I.th ≤ weitzman I.dist Finset.univ

end Problem
