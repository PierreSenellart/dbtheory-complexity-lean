import Problem
import Mathlib

/-!
# The reduction from the 0/1 permanent to the knapsack game

A Boolean table `A` with `n` rows is read as an `n × n` 0/1 matrix (`A[i][j]`, missing entries
`false`). It is mapped to the knapsack game with items `1, …, n² + 1`:

* item `1` has weight `1`; it is the player whose Shapley value is asked for;
* item `k + 2` (`k < n²`) stands for the cell `(i, j) = (k / n, k % n)`; if `A[i][j]` holds, its
  weight is `2^{B i} + 2^{B (n + j)}` with `B = n² + 1`, otherwise it is `d + 1`;
* the capacity is `d = ∑_{c < 2n} 2^{B c}`.
-/

namespace Proof

/-- Width (in bits) of a digit block. -/
def blk (n : ℕ) : ℕ := n * n + 1

/-- The capacity `∑_{c < 2n} 2^{B c}`. -/
def capOf (n : ℕ) : ℕ := ((List.range (2 * n)).map fun c => 2 ^ (blk n * c)).sum

/-- The weight of the item of cell `k` (row `k / n`, column `k % n`). -/
def edgeWeight (A : List (List Bool)) (k : ℕ) : ℕ :=
  if (A.getD (k / A.length) []).getD (k % A.length) false then
    2 ^ (blk A.length * (k / A.length)) + 2 ^ (blk A.length * (A.length + k % A.length))
  else capOf A.length + 1

/-- The weights of the cell items. -/
def weightList (A : List (List Bool)) : List ℕ :=
  (List.range (A.length * A.length)).map (edgeWeight A)

/-- The knapsack instance of a table: the Shapley value of the weight-one item `1`. -/
def red (A : List (List Bool)) : Problem.Instance :=
  ⟨1 :: weightList A, capOf A.length, 1⟩

/-- The multiplier `(n + 1)! (n² - n)!`. -/
def mult (n : ℕ) : ℕ := (n + 1).factorial * (n * n - n).factorial

/-- Recover the permanent from the count. -/
def post (x : List (List Bool) × ℕ) : ℕ := x.2 / mult x.1.length

end Proof
