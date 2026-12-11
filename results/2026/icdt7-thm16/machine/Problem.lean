import Mathlib

/-!
# The problems `EXP⟨r, e_md⟩` of Theorem 16 (Standke, Tziavelis, Gatterbauer, Kimelfeld)

The ranking function `r` is fixed (one of `r^asc_Max`, `r^dsc_Max`, `r_Sum`, `r_Lex`), the
effect function is the maximum displacement `e_md`, the entries of the matrix `M` are in
`{0, 1}`, and the distribution `Π` is the uniform distribution on `{0, 1}^m`, where `m` is the
number of columns of `M`.  The quantity of interest is the expectation
`E_{u ∼ Π}[e_md(r(M ◦ u))]`, where `e_md` is measured against the original order `π₀ = r(M)`.
Since `Π` is uniform on the `2^m` vectors of `{0,1}^m`, this expectation equals
`count r M / 2^m`, where `count r M` is the sum of `e_md(r(M ◦ u))` over all `u ∈ {0,1}^m`.
-/

namespace Problem

/-- The fixed part of the input: the ranking function, one of the four of Theorem 16.
`maxAsc` is `r^asc_Max`, `maxDsc` is `r^dsc_Max`, `sum` is `r_Sum` (which stands for
`r^asc_Sum` in the paper), and `lex` is `r_Lex` (lexicographic, left to right, each column
ascending). -/
inductive Param : Type
  | maxAsc
  | maxDsc
  | sum
  | lex
  deriving DecidableEq, Repr

/-- The measured part of the input: the matrix `M` with entries in `{0, 1}`, given as the list
of its rows, each row being the list of its entries (`true` stands for `1`, `false` for `0`).
The distribution `Π` (uniform on `{0,1}^m`) is determined by the number `m` of columns of `M`
and is therefore not a separate part of the input. -/
def Instance : Type := List (List Bool)

/-- The size of a matrix: the number of its entries plus the number of its rows plus one
(each entry is one bit; each row and the matrix carry one delimiter). -/
def size (M : Instance) : ℕ :=
  ((M : List (List Bool)).map (fun row => row.length + 1)).sum + 1

/-- The number `m` of columns of a matrix (the length of its first row; `0` if it has no
rows). -/
def numCols (M : List (List Bool)) : ℕ := (M.headD []).length

/-- A list of rows is a matrix if all its rows have the same length `m`. -/
def WellFormed (M : List (List Bool)) : Bool :=
  M.all (fun row => row.length == numCols M)

/-- The rational number `0` or `1` represented by a bit. -/
def bitToRat (b : Bool) : ℚ := if b then 1 else 0

/-- The row `t ◦ u` of the matrix `M ◦ u`: the `j`th entry of the row `t` multiplied by the
`j`th weight `u_j`. -/
def weightRow (t : List Bool) (u : List ℚ) : List ℚ :=
  List.zipWith (fun a w => bitToRat a * w) t u

/-- The score `Sum` of a row: the sum of its entries. -/
def rowSum (t : List ℚ) : ℚ := t.sum

/-- The score `Max` of a row: the maximum of its entries (`⊥` for a row with no entries; all
rows of a matrix have the same length, so on a matrix with no columns all rows are tied). -/
def rowMax (t : List ℚ) : WithBot ℚ := t.maximum

/-- Strict lexicographic order (left to right, each column ascending) on rows of the same
length: `lexLt s t` holds if `s` comes strictly before `t`. -/
def lexLt : List ℚ → List ℚ → Bool
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && lexLt as bs)
  | _, _ => false

/-- `ahead r s t`: under the ranking function `r`, the row `s` is placed strictly before the
row `t` independently of tie-breaking. -/
def ahead : Param → List ℚ → List ℚ → Bool
  | .maxAsc, s, t => decide (rowMax s < rowMax t)
  | .maxDsc, s, t => decide (rowMax t < rowMax s)
  | .sum, s, t => decide (rowSum s < rowSum t)
  | .lex, s, t => lexLt s t

/-- `precedes r A j i`: in the ranking `r(A)` of the rows of the matrix `A` (with rows
`A 0, …, A (n-1)`), row `j` comes before row `i`.  Ties are broken by the row index: if neither
row is strictly ahead of the other, the row with the smaller index comes first. -/
def precedes (r : Param) {n : ℕ} (A : Fin n → List ℚ) (j i : Fin n) : Bool :=
  ahead r (A j) (A i) || (!ahead r (A i) (A j) && decide (j < i))

/-- The permutation `r(A) ∈ S_n`, as the map sending each row `i` to its position
`r(A)(i) ∈ [n]`, i.e. one plus the number of rows that come before it. -/
def rank (r : Param) {n : ℕ} (A : Fin n → List ℚ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => precedes r A j i = true)).card + 1

/-- The maximum displacement `e_md(π) = max_{1 ≤ i ≤ n} |π(i) - π₀(i)|` of the permutation `π`
with respect to the original permutation `π₀` (`0` when `n = 0`). -/
def maxDisplacement {n : ℕ} (π₀ π : Fin n → ℕ) : ℕ :=
  Finset.univ.sup (fun i => Int.natAbs ((π i : ℤ) - (π₀ i : ℤ)))

/-- The rows of the matrix `M ◦ u` for a weight vector `u` (given as the list of its `m`
entries). -/
def weightedRows (M : List (List Bool)) (u : List ℚ) : Fin M.length → List ℚ :=
  fun i => weightRow (M.get i) u

/-- The weight vector `u ∈ {0,1}^m` as a list of rationals. -/
def weightVector {m : ℕ} (u : Fin m → Bool) : List ℚ :=
  List.ofFn (fun j => bitToRat (u j))

/-- The effect `e_md(r(M ◦ u))` for a weight vector `u ∈ {0,1}^m`, measured against the
original order `π₀ = r(M)` (that is, `r(M ◦ (1, …, 1))`). -/
def effect (r : Param) (M : List (List Bool)) {m : ℕ} (u : Fin m → Bool) : ℕ :=
  maxDisplacement
    (rank r (weightedRows M (List.replicate m 1)))
    (rank r (weightedRows M (weightVector u)))

/-- The number asked for: `2^m · E_{u ∼ Π}[e_md(r(M ◦ u))]` with `Π` the uniform distribution
on `{0,1}^m`, i.e. the sum of `e_md(r(M ◦ u))` over all `u ∈ {0,1}^m`.  It is `0` when the rows
of `M` do not all have the same length. -/
def count (r : Param) (M : Instance) : ℕ :=
  if WellFormed M then
    ∑ u : Fin (numCols M) → Bool, effect r M u
  else 0

end Problem
