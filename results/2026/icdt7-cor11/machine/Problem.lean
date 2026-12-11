import Mathlib

/-!
# EXP⟨r_Sum, e⟩ for the uniform distribution on {0,1}^m

Expected effect computation `EXP⟨r_Sum, e⟩` (Standke, Tziavelis, Gatterbauer, Kimelfeld,
"The Importance of Parameters in Ranking Functions", Section 3), for the effect functions
`e ∈ {e_kτ, e_Ham, e_pos, e^k_top}` of Corollary 11, the ranking function `r_Sum`
(= `r^asc_Sum`, ties broken by row index), a matrix with rational entries encoded in binary,
and the distribution `Π` equal to the uniform distribution on `{0,1}^m`.

The expected value `E_{u ∼ Π}[e(r_Sum(M ∘ u))]` is a rational number; `count` returns a natural
number `N` that determines it and is determined by it (see `Problem.NOTES.md`):
* `e_kτ`, `e_Ham`:  value `= N / 2^m`, with `N = ∑_u e(π_u)`;
* `e_pos`:          value `= N / 2^m - π₀(i)`, with `N = ∑_u π_u(i)`;
* `e^k_top`:        value `= N / 2^m - 1[π₀(i) ≤ k]`, with `N = #{u | π_u(i) ≤ k}`.
-/

namespace Problem

/-- The fixed part of the input: the effect function `e` among `e_kτ` (Kendall's tau),
`e_Ham` (Hamming distance), `e_pos` (position), and `e^k_top` (top-`k` membership) together
with its number `k ≥ 1`. The ranking function `r_Sum` and the distribution (uniform on
`{0,1}^m`) are the same for all values of the parameter. -/
inductive Param : Type
  | kendallTau
  | hamming
  | position
  | topK (k : ℕ+)
  deriving DecidableEq

/-- The measured part of the input.
* `matrix`: the matrix `M`, as the list of its rows (row `t` of the paper is the element of
  index `t - 1`); each entry is a pair `(a, b)` of integers standing for the rational `a / b`.
* `row`: the row number `i ∈ {1, …, n}` of the local effects `e_pos` and `e^k_top`
  (1-based, as in the paper); it is ignored by the global effects `e_kτ` and `e_Ham`. -/
structure Instance : Type where
  matrix : List (List (ℤ × ℤ))
  row : ℕ
  deriving DecidableEq

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def natBits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Length of the binary representation of an integer: a sign bit plus the bits of its
absolute value. -/
def intBits (z : ℤ) : ℕ := 1 + natBits z.natAbs

/-- Size of an instance: every integer of every entry `(a, b)` counted in binary, plus one
delimiter per row, plus the row number `i` in binary. -/
def size (I : Instance) : ℕ :=
  (I.matrix.map (fun r => 1 + (r.map (fun p => intBits p.1 + intBits p.2)).sum)).sum
    + natBits I.row

/-- Number `n` of rows of the matrix. -/
def numRows (I : Instance) : ℕ := I.matrix.length

/-- Number `m` of columns of the matrix (the length of its first row; `0` if it has no row). -/
def numCols (I : Instance) : ℕ := (I.matrix.headD []).length

/-- Well-formedness: all rows have length `m` and every denominator is nonzero. -/
def wellFormed (I : Instance) : Bool :=
  I.matrix.all (fun r => r.length == numCols I && r.all (fun p => p.2 != 0))

/-- The rational number `a / b` encoded by the pair `(a, b)`. -/
def ratOf (p : ℤ × ℤ) : ℚ := (p.1 : ℚ) / (p.2 : ℚ)

/-- Entry of the matrix in (0-based) row `a` and (0-based) column `j`. -/
def entry (I : Instance) (a j : ℕ) : ℚ := ratOf ((I.matrix.getD a []).getD j (0, 1))

/-- `Sum` score of (0-based) row `a` of the weighted matrix `M ∘ w`, i.e. `∑_j w_j · M[a][j]`. -/
def score (I : Instance) (w : ℕ → ℚ) (a : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (numCols I), w j * entry I a j

/-- Position `r_Sum(M ∘ w)(a) ∈ {1, …, n}` of (0-based) row `a` in the ranking by increasing
`Sum` score of `M ∘ w`, ties being broken by the row index (lower index first). -/
def rank (I : Instance) (w : ℕ → ℚ) (a : ℕ) : ℕ :=
  1 + ((Finset.range (numRows I)).filter
        (fun b => score I w b < score I w a ∨ (score I w b = score I w a ∧ b < a))).card

/-- The weight vector of all ones (the original matrix `M = M ∘ 1`). -/
def onesWeight : ℕ → ℚ := fun _ => 1

/-- The weight vector of `u ∈ {0,1}^m` (extended by `0` beyond column `m`). -/
def weightOf {m : ℕ} (u : Fin m → Fin 2) : ℕ → ℚ :=
  fun j => if h : j < m then ((u ⟨j, h⟩ : ℕ) : ℚ) else 0

/-- Original order `π₀ = r_Sum(M)`, as the position of each (0-based) row. -/
def pi0 (I : Instance) : ℕ → ℕ := rank I onesWeight

/-- Order `π_u = r_Sum(M ∘ u)` for `u ∈ {0,1}^m`, as the position of each (0-based) row. -/
def piU (I : Instance) (u : Fin (numCols I) → Fin 2) : ℕ → ℕ := rank I (weightOf u)

/-- Kendall's tau distance `e_kτ(π)` between `π` and `π₀`: the number of pairs of rows whose
relative order differs in `π` and `π₀`. -/
def kendallTau (n : ℕ) (π₀ π : ℕ → ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter
      (fun ab => π₀ ab.1 < π₀ ab.2 ∧ π ab.1 > π ab.2)).card

/-- Hamming distance `e_Ham(π) = ∑_i 1[π(i) ≠ π₀(i)]`. -/
def hamming (n : ℕ) (π₀ π : ℕ → ℕ) : ℕ :=
  ((Finset.range n).filter (fun a => π a ≠ π₀ a)).card

/-- The number determining the expected effect `E_{u ∼ U({0,1}^m)}[e(r_Sum(M ∘ u))]`, and `0`
on malformed instances (rows of different lengths, a zero denominator, or, for the local
effects, a row number outside `{1, …, n}`). -/
def count (p : Param) (I : Instance) : ℕ :=
  if wellFormed I then
    match p with
    | .kendallTau =>
        ∑ u : Fin (numCols I) → Fin 2, kendallTau (numRows I) (pi0 I) (piU I u)
    | .hamming =>
        ∑ u : Fin (numCols I) → Fin 2, hamming (numRows I) (pi0 I) (piU I u)
    | .position =>
        if 1 ≤ I.row ∧ I.row ≤ numRows I then
          ∑ u : Fin (numCols I) → Fin 2, piU I u (I.row - 1)
        else 0
    | .topK k =>
        if 1 ≤ I.row ∧ I.row ≤ numRows I then
          (Finset.univ.filter
            (fun u : Fin (numCols I) → Fin 2 => piU I u (I.row - 1) ≤ (k : ℕ))).card
        else 0
  else 0

end Problem
