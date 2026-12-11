import Mathlib

/-!
# The counting problem behind `PREC⟨rSum⟩` under the uniform distribution on `{0,1}^m`

The problem `PREC⟨r⟩` (precedence probability computation) takes a matrix `M` with two rows
and `m` columns, together with a distribution `Π` over weight vectors, and asks for
`P_{u ∼ Π}[s(1) < s(2)]` where `s = r(M ∘ u)`; here `M ∘ u` multiplies the `j`-th column of
`M` by `u_j`. We fix `r = rSum` (ranking by increasing row sum, ties broken by row index) and
`Π` the uniform distribution on `{0,1}^m`. The probability is then a number of weight vectors
`u ∈ {0,1}^m` divided by `2^m`; `count` is that number of weight vectors.
-/

namespace Problem

/-- An instance is a rational matrix `M` with two rows, given as the list of its columns:
the `j`-th element `(a, b)` of the list is the `j`-th column, with `a = M[1][j]` (entry in
the first row) and `b = M[2][j]` (entry in the second row). The number of columns `m` is the
length of the list. The distribution is the uniform distribution on `{0,1}^m`, which is
determined by `m`. -/
def Instance : Type := List (ℚ × ℚ)

/-- Length of the binary representation of a natural number (at least one digit). -/
def bitLength (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of a rational number `a / b` represented as a pair of integers in binary
(numerator with a sign bit, and denominator). -/
def ratSize (q : ℚ) : ℕ := 1 + bitLength q.num.natAbs + bitLength q.den

/-- Size of an instance: the binary size of all matrix entries, plus a constant amount per
column for the uniform distribution over `{0,1}` of that column's weight (two value/probability
pairs `(0, 1/2)` and `(1, 1/2)`, each component of binary size bounded by a constant, here
counted as `1` per column). -/
def size (I : Instance) : ℕ :=
  (I.map fun c => ratSize c.1 + ratSize c.2 + 1).sum

/-- Number of columns `m` of the matrix of an instance. -/
def numCols (I : Instance) : ℕ := I.length

/-- The matrix `M ∈ M_{2×m}` of an instance, as a function of row index (`0` for the first
row, `1` for the second) and column index. -/
def matrix (I : Instance) : Fin 2 → Fin (numCols I) → ℚ :=
  fun i j => if i = 0 then (I.get j).1 else (I.get j).2

/-- The matrix `M ∘ u`: column `j` of `M` multiplied by the weight `u j`. -/
def weighted {n m : ℕ} (M : Fin n → Fin m → ℚ) (u : Fin m → ℚ) : Fin n → Fin m → ℚ :=
  fun i j => M i j * u j

/-- The Sum score of row `i` of a matrix: the sum of its entries. -/
def sumScore {n m : ℕ} (M : Fin n → Fin m → ℚ) (i : Fin n) : ℚ :=
  ∑ j, M i j

/-- The ranking function `rSum` (by increasing Sum score, ties broken by the row index, the row
with the smaller index taking precedence): the position (starting from `0`) of row `i` in the
ranking of the rows of `M` is the number of rows `i'` that precede it, i.e. those with a smaller
score, or with the same score and a smaller index. This defines a permutation of the rows. -/
def rSum {n m : ℕ} (M : Fin n → Fin m → ℚ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun i' : Fin n =>
    sumScore M i' < sumScore M i ∨ (sumScore M i' = sumScore M i ∧ i' < i)).card

/-- A weight vector `u ∈ {0,1}^m`, seen as a vector of rationals. -/
def weightVector {m : ℕ} (u : Fin m → Fin 2) : Fin m → ℚ :=
  fun j => ((u j : ℕ) : ℚ)

/-- The number of weight vectors `u ∈ {0,1}^m` such that, writing `s = rSum(M ∘ u)`, we have
`s(1) < s(2)`, i.e. the first row precedes the second row in the ranking of `M ∘ u`.
Dividing it by `2^m` gives the precedence probability `P_{u ∼ Π}[s(1) < s(2)]` for `Π` the
uniform distribution on `{0,1}^m`. -/
def count (I : Instance) : ℕ :=
  (Finset.univ.filter fun u : Fin (numCols I) → Fin 2 =>
    rSum (weighted (matrix I) (weightVector u)) 0 <
      rSum (weighted (matrix I) (weightVector u)) 1).card

end Problem
