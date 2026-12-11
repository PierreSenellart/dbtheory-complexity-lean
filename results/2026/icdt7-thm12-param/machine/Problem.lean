import Mathlib

/-!
# The problems `EXP⟨r, e^k_top⟩` with `k` fixed, on `{0,1}`-matrices and uniform weights

Standke, Tziavelis, Gatterbauer, Kimelfeld, *The Importance of Parameters in Ranking
Functions* (ICDT 2026), Theorem 12, first claim, with `k` a parameter: for a ranking function
`r ∈ {r^asc_Max, r_Sum, r_Lex}` and a number `k ≥ 1` (fixed), given a matrix `M` with entries
in `{0, 1}`, the uniform distribution `Π` on `{0, 1}^m` (`m` the number of columns of `M`) and
a row number `i`, compute `E_{u ∼ Π} [e^k_top(i, r(M ∘ u))]`.

The expectation is a rational number `E ∈ [-1, 1]`; the problem asks for the natural number
`count = 2^m · (E + 1) = ∑_{u ∈ {0,1}^m} (1 + e^k_top(i, r(M ∘ u)))`, from which
`E = count / 2^m - 1`.
-/

namespace Problem

/-! ## Ranking functions (Section 2 of the paper) -/

/-- The three ranking functions of the result: `r^asc_Max` (increasing maximum of the row),
`r_Sum` (that is, `r^asc_Sum`: increasing sum of the row), and `r_Lex` (lexicographic order of
the rows, left to right, each column ascending). -/
inductive RankingFunction where
  | maxAsc
  | sum
  | lex
  deriving DecidableEq, Repr

/-- A matrix over the rationals, given as the list of its rows (row `t` of the paper is the
entry of index `t - 1`). -/
abbrev QMatrix := List (List ℚ)

/-- `r.strictlyBefore a b` holds when the row `a` comes strictly before the row `b` under the
order that defines `r`, before tie-breaking: smaller maximum for `r^asc_Max` (the maximum of
the empty row is `⊥`, which only matters when there are no columns, where all rows are tied),
smaller sum for `r_Sum`, and lexicographically smaller (lower numbers first) for `r_Lex`. -/
def RankingFunction.strictlyBefore : RankingFunction → List ℚ → List ℚ → Bool
  | .maxAsc, a, b => decide (a.maximum < b.maximum)
  | .sum, a, b => decide (a.sum < b.sum)
  | .lex, a, b => decide (List.Lex (· < ·) a b)

/-- Row `i'` precedes row `i` (indices from `0`) in the ranking `r(M)`: either `i'` comes
strictly before `i` under `r`, or the two rows are tied (neither comes strictly before the
other) and `i' < i` (tie-breaking by row index, Section 2). -/
def precedes (r : RankingFunction) (M : QMatrix) (i' i : ℕ) : Bool :=
  let a := M.getD i' []
  let b := M.getD i []
  r.strictlyBefore a b ||
    (!r.strictlyBefore a b && !r.strictlyBefore b a && decide (i' < i))

/-- The permutation `π = r(M)`, as the map from a row (index from `0`) to its position
`π(row) ∈ {1, …, n}`: one plus the number of rows that precede it. -/
def ranking (r : RankingFunction) (M : QMatrix) (i : ℕ) : ℕ :=
  ((List.range M.length).filter (fun i' => precedes r M i' i)).length + 1

/-! ## Weights, effect, expectation (Section 3 of the paper) -/

/-- `M ∘ u`: the `j`-th column of `M` multiplied by the weight `u_j`. -/
def weighted (M : QMatrix) (u : List ℚ) : QMatrix :=
  M.map fun row => List.zipWith (· * ·) row u

/-- Top-`k` membership effect `e^k_top(i, π) = 1_{π(i) ≤ k} - 1_{π₀(i) ≤ k}`, where `π₀` is
the original ranking. -/
def topMembership (k : ℕ) (π π₀ : ℕ → ℕ) (i : ℕ) : ℤ :=
  (if π i ≤ k then 1 else 0) - (if π₀ i ≤ k then 1 else 0)

/-! ## Fixed part and instances -/

/-- The fixed part: the ranking function, one of `r^asc_Max`, `r_Sum`, `r_Lex`, and the
number `k ≥ 1` of the top-`k` membership effect `e^k_top`. -/
structure Param where
  ranking : RankingFunction
  k : ℕ+

/-- An instance: the matrix `M` with entries in `{0, 1}` (`true` for `1`, `false` for `0`),
as the list of its rows, and the row number `i` of the effect, counted from `1` as in the
paper. The distribution `Π` is the uniform distribution on `{0, 1}^m`, where `m` is the
number of columns of `M`; it is determined by `m` and is not stored. -/
structure Instance where
  matrix : List (List Bool)
  row : ℕ

namespace Instance

/-- The number `n` of rows. -/
def numRows (x : Instance) : ℕ := x.matrix.length

/-- The number `m` of columns: the length of the first row (`0` if there is no row). -/
def numCols (x : Instance) : ℕ := (x.matrix.headD []).length

/-- Well-formedness: all rows have `m` entries, and `1 ≤ i ≤ n`. -/
def valid (x : Instance) : Bool :=
  x.matrix.all (fun row => row.length == x.numCols) && 1 ≤ x.row && x.row ≤ x.numRows

/-- The matrix `M` over the rationals (`0` and `1`). -/
def qmatrix (x : Instance) : QMatrix :=
  x.matrix.map fun row => row.map fun b => if b then (1 : ℚ) else 0

end Instance

/-- A weight vector `u ∈ {0, 1}^m`, as a list of rationals. -/
def weightVector {m : ℕ} (u : Fin m → Bool) : List ℚ :=
  List.ofFn fun j => if u j then (1 : ℚ) else 0

/-- The effect `e^k_top(i, r(M ∘ u))` for the weight vector `u`, with original ranking
`π₀ = r(M)` (the row `i` of the paper is the row of index `i - 1`). -/
def effect (p : Param) (x : Instance) (u : Fin x.numCols → Bool) : ℤ :=
  topMembership p.k
    (ranking p.ranking (weighted x.qmatrix (weightVector u)))
    (ranking p.ranking x.qmatrix)
    (x.row - 1)

/-- The value `E_{u ∼ Π} [e^k_top(i, r(M ∘ u))]` for `Π` uniform on `{0, 1}^m`. -/
def expectedEffect (p : Param) (x : Instance) : ℚ :=
  (∑ u : Fin x.numCols → Bool, (effect p x u : ℚ)) / 2 ^ x.numCols

/-! ## Size and count -/

/-- Size of an instance: one symbol per entry of `M`, one separator per row, two
value–probability pairs (`(0, 1/2)` and `(1, 1/2)`, of constant size) per column for the
encoding of `Π`, and the binary length of the row number `i`. -/
def size (x : Instance) : ℕ :=
  (x.matrix.map List.length).sum + x.numRows + 2 * x.numCols + Nat.size x.row + 1

/-- The number asked for: `∑_{u ∈ {0,1}^m} (1 + e^k_top(i, r(M ∘ u)))`, which equals
`2^m · (E_{u ∼ Π}[e^k_top(i, r(M ∘ u))] + 1)` (see `count_eq`); `0` on an ill-formed
instance. -/
def count (p : Param) (x : Instance) : ℕ :=
  if x.valid then
    (∑ u : Fin x.numCols → Bool, (1 + effect p x u)).toNat
  else 0

lemma one_add_effect_nonneg (p : Param) (x : Instance) (u : Fin x.numCols → Bool) :
    0 ≤ 1 + effect p x u := by
  unfold effect topMembership
  split_ifs <;> norm_num

/-- On a well-formed instance, `count = 2^m · (E + 1)`. -/
theorem count_eq (p : Param) (x : Instance) (h : x.valid = true) :
    (count p x : ℚ) = 2 ^ x.numCols * (expectedEffect p x + 1) := by
  have hnn : 0 ≤ ∑ u : Fin x.numCols → Bool, (1 + effect p x u) :=
    Finset.sum_nonneg fun u _ => one_add_effect_nonneg p x u
  simp only [count, h, ite_true, expectedEffect]
  rw [show ((∑ u : Fin x.numCols → Bool, (1 + effect p x u)).toNat : ℚ)
      = ((∑ u : Fin x.numCols → Bool, (1 + effect p x u) : ℤ) : ℚ) by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]]
  push_cast
  rw [Finset.sum_add_distrib]
  simp [Fintype.card_bool, Fintype.card_fin]
  field_simp
  ring

end Problem
