import Mathlib

/-!
# The family of decision problems `p`-BMCF (`p`-Boolean Matrix Column Flipping)

For a fixed integer `p ≥ 0`, the input of `p`-BMCF is a Boolean matrix `B` of dimension
`m × n` together with an integer `ℓ ≤ n`.  The question is whether there is a set
`T ⊆ {1, …, n}` with `|T| ≤ ℓ` such that, after flipping every column of `B` whose index is
in `T`, at least `m - p` rows of the resulting matrix have weight (number of `1`s) at most
`|T| - 1`.
-/

namespace Problem

/-- The fixed part of the input: the integer `p ≥ 0`. -/
abbrev Param : Type := ℕ

/-- The measured part of the input: a Boolean matrix given as the list of its rows (each row
a list of Booleans, `true` standing for `1`), its number of columns `n`, and the integer `ℓ`. -/
structure Instance : Type where
  /-- The number `n` of columns of the matrix. -/
  numCols : ℕ
  /-- The rows of the matrix `B`; their number is `m`. -/
  rows : List (List Bool)
  /-- The integer bound `ℓ`. -/
  ell : ℤ
  deriving DecidableEq, Repr

/-- Number of bits of the binary representation of an integer (one sign bit plus the
binary length of its absolute value). -/
def intBits (z : ℤ) : ℕ := 1 + Nat.size z.natAbs

/-- Size of an instance: one bit per matrix entry, one unit per row (as separator), plus the
binary lengths of `n` and of `ℓ`. -/
def size (I : Instance) : ℕ :=
  (I.rows.map List.length).sum + I.rows.length + Nat.size I.numCols + intBits I.ell

/-- The matrix is well formed: every row has exactly `n` entries. -/
def Instance.WellFormed (I : Instance) : Prop :=
  ∀ r ∈ I.rows, r.length = I.numCols

/-- Weight of a row (the number of `1`s in it) after flipping the columns whose
(0-based) index lies in `T`. -/
def flippedWeight {n : ℕ} (T : Finset (Fin n)) (r : List Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => (r.getD j.val false != decide (j ∈ T)) = true)).card

/-- Number of rows whose weight, after flipping the columns in `T`, is at most `|T| - 1`
(i.e. `weight + 1 ≤ |T|`, computed without truncated subtraction). -/
def numLightRows {n : ℕ} (T : Finset (Fin n)) (rows : List (List Bool)) : ℕ :=
  (rows.filter (fun r => decide (flippedWeight T r + 1 ≤ T.card))).length

/-- Yes-instances of `p`-BMCF: the matrix is a well-formed `m × n` Boolean matrix, `ℓ ≤ n`,
and there is a set `T` of column indices with `|T| ≤ ℓ` such that, after flipping the columns
in `T`, at least `m - p` rows have weight at most `|T| - 1`. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  I.WellFormed ∧ I.ell ≤ (I.numCols : ℤ) ∧
    ∃ T : Finset (Fin I.numCols), (T.card : ℤ) ≤ I.ell ∧
      I.rows.length ≤ numLightRows T I.rows + p

end Problem
