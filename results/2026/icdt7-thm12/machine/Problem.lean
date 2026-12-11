import Mathlib

/-!
# The problems `EXP⟨r, e^k_top⟩` of Theorem 12

Standke, Tziavelis, Gatterbauer, Kimelfeld, *The Importance of Parameters in Ranking Functions*.

The fixed part is the ranking function `r ∈ {r^asc_Max, r^dsc_Max, r_Sum, r_Lex}`.
The measured part is a matrix `M` with entries in `{0, 1}`, a row number `i` and the number `k`;
the distribution `Π` is the uniform distribution on `{0, 1}^m` (`m` the number of columns).
The goal of `EXP⟨r, e^k_top⟩` is the rational number
`E_{u ∼ Π} [e^k_top(i, r(M ∘ u))]`, where `e^k_top(i, π) = 1_{π(i) ≤ k} - 1_{π₀(i) ≤ k}` and
`π₀ = r(M)`. The natural number `count` is the number of `u ∈ {0,1}^m` such that row `i` is at
position `≤ k` in `r(M ∘ u)`; the expectation equals `count / 2^m - 1_{π₀(i) ≤ k}`
(see `expectedTopK` and `expectedTopK_eq`).
-/

namespace Problem

/-- The ranking functions of Theorem 12: `r^asc_Max`, `r^dsc_Max`, `r_Sum` (that is,
`r^asc_Sum`) and `r_Lex` (lexicographic, left to right, each column ascending). -/
inductive Param : Type
  | maxAsc
  | maxDsc
  | sum
  | lex
  deriving DecidableEq, Repr

/-- The measured part of the input.
* `numCols` is the number `m` of columns (it determines the distribution `Π`, the uniform
  distribution on `{0, 1}^m`);
* `rows` is the list of the rows `t₁, …, tₙ` of the matrix `M`, each row a list of entries in
  `{0, 1}` (`false` = 0, `true` = 1);
* `row` is the row number `i` of the effect, `1 ≤ i ≤ n` (rows are numbered from 1);
* `k` is the number `k` of the top-`k` membership effect. -/
structure Instance : Type where
  numCols : ℕ
  rows : List (List Bool)
  row : ℕ
  k : ℕ
  deriving DecidableEq, Repr

/-- Size of an instance: one bit per matrix entry plus one unit per row, `m` units for the
`m` columns and the representation of the distribution `Π` (two value–probability pairs per
column), and the binary lengths of `i` and of `k`. -/
def size (I : Instance) : ℕ :=
  I.numCols + (I.rows.map (fun t => t.length + 1)).sum + Nat.size I.row + Nat.size I.k

/-! ### Ranking functions on rational matrices -/

/-- The score `Max` of a row; the maximum of the empty row is `⊥`. -/
def rowMax {m : ℕ} (v : Fin m → ℚ) : WithBot ℚ :=
  Finset.univ.sup (fun j => ((v j : ℚ) : WithBot ℚ))

/-- The score `Sum` of a row. -/
def rowSum {m : ℕ} (v : Fin m → ℚ) : ℚ :=
  ∑ j, v j

/-- Strict lexicographic order (left to right, each column ascending) on rows. -/
def lexLt {m : ℕ} (v w : Fin m → ℚ) : Prop :=
  ∃ j : Fin m, (∀ j' : Fin m, j' < j → v j' = w j') ∧ v j < w j

instance {m : ℕ} (v w : Fin m → ℚ) : Decidable (lexLt v w) := by
  unfold lexLt; infer_instance

/-- `precedes r M a b`: in the ranking `r(M)` of the rows of the `n × m` matrix `M`, row `a`
comes before row `b`. Ties are broken by row index (the smaller index comes first). -/
def precedes {n m : ℕ} (r : Param) (M : Fin n → Fin m → ℚ) (a b : Fin n) : Prop :=
  match r with
  | .maxAsc => rowMax (M a) < rowMax (M b) ∨ (rowMax (M a) = rowMax (M b) ∧ a < b)
  | .maxDsc => rowMax (M a) > rowMax (M b) ∨ (rowMax (M a) = rowMax (M b) ∧ a < b)
  | .sum => rowSum (M a) < rowSum (M b) ∨ (rowSum (M a) = rowSum (M b) ∧ a < b)
  | .lex => lexLt (M a) (M b) ∨ (M a = M b ∧ a < b)

instance {n m : ℕ} (r : Param) (M : Fin n → Fin m → ℚ) (a b : Fin n) :
    Decidable (precedes r M a b) := by
  cases r <;> unfold precedes <;> infer_instance

/-- The permutation `π = r(M) ∈ Sₙ`, given by the position `π(a) ∈ {1, …, n}` of each row `a`:
one plus the number of rows that precede `a`. -/
def rankPos {n m : ℕ} (r : Param) (M : Fin n → Fin m → ℚ) (a : Fin n) : ℕ :=
  (Finset.univ.filter (fun b => precedes r M b a)).card + 1

/-- The weighted matrix `M ∘ u`: the `j`-th column of `M` multiplied by `u j`. -/
def weighted {n m : ℕ} (M : Fin n → Fin m → ℚ) (u : Fin m → ℚ) : Fin n → Fin m → ℚ :=
  fun a j => M a j * u j

/-- The top-`k` membership effect `e^k_top(i, π) = 1_{π(i) ≤ k} - 1_{π₀(i) ≤ k}`, for the
original permutation `π₀` and the permutation `π` (both given by positions). -/
def topKMembership {n : ℕ} (k : ℕ) (π₀ π : Fin n → ℕ) (i : Fin n) : ℤ :=
  (if π i ≤ k then 1 else 0) - (if π₀ i ≤ k then 1 else 0)

/-! ### Instances -/

/-- The matrix of an instance, as an `n × m` rational matrix with entries `0` and `1`
(`n` is the number of rows). -/
def matrix (I : Instance) : Fin I.rows.length → Fin I.numCols → ℚ :=
  fun a j => if (I.rows.get a).getD j.val false then 1 else 0

/-- A weight vector `u ∈ {0, 1}^m`, as a rational vector. -/
def weightVec {m : ℕ} (u : Fin m → Bool) : Fin m → ℚ :=
  fun j => if u j then 1 else 0

/-- An instance is well formed when every row has exactly `m` entries and the row number `i`
is in `{1, …, n}`. -/
def WellFormed (I : Instance) : Prop :=
  (∀ t ∈ I.rows, t.length = I.numCols) ∧ 1 ≤ I.row ∧ I.row ≤ I.rows.length

instance (I : Instance) : Decidable (WellFormed I) := by
  unfold WellFormed; infer_instance

/-- The row `i` of an instance, as an element of `Fin n` (rows numbered from 0 internally). -/
def rowIdx (I : Instance) (h : WellFormed I) : Fin I.rows.length :=
  ⟨I.row - 1, by have := h.2; omega⟩

/-- The value of `EXP⟨r, e^k_top⟩` on a well-formed instance:
`E_{u ∼ Π}[e^k_top(i, r(M ∘ u))]` with `Π` the uniform distribution on `{0,1}^m` and
`π₀ = r(M)`; it is `0` on an instance that is not well formed. -/
def expectedTopK (r : Param) (I : Instance) : ℚ :=
  if h : WellFormed I then
    ∑ u : Fin I.numCols → Bool, (1 / 2 ^ I.numCols : ℚ) *
      (topKMembership I.k (rankPos r (matrix I))
        (rankPos r (weighted (matrix I) (weightVec u))) (rowIdx I h) : ℚ)
  else 0

/-- The counting problem: on a well-formed instance, the number of weight vectors
`u ∈ {0, 1}^m` such that row `i` is at position at most `k` in `r(M ∘ u)`;
`0` on an instance that is not well formed. -/
def count (r : Param) (I : Instance) : ℕ :=
  if h : WellFormed I then
    (Finset.univ.filter (fun u : Fin I.numCols → Bool =>
      rankPos r (weighted (matrix I) (weightVec u)) (rowIdx I h) ≤ I.k)).card
  else 0

/-- The value of `EXP⟨r, e^k_top⟩` is determined by `count` and conversely:
`E = count / 2^m - 1_{π₀(i) ≤ k}`. -/
theorem expectedTopK_eq (r : Param) (I : Instance) (h : WellFormed I) :
    expectedTopK r I = (count r I : ℚ) / 2 ^ I.numCols -
      (if rankPos r (matrix I) (rowIdx I h) ≤ I.k then 1 else 0) := by
  simp only [expectedTopK, count, h, dite_true, topKMembership]
  rw [← Finset.mul_sum]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2 : (2 : ℚ) ^ I.numCols ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [nsmul_eq_mul]
  push_cast
  field_simp

end Problem
