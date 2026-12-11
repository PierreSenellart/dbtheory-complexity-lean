# Notes on `Problem.lean`

Formalizes the problems `EXP⟨r, e_md⟩` of Theorem 16 of *The Importance of Parameters in
Ranking Functions* (Standke, Tziavelis, Gatterbauer, Kimelfeld), as restricted in that
theorem: `r ∈ {r^asc_Max, r^dsc_Max, r_Sum, r_Lex}`, entries of `M` in `{0,1}`, and `Π` is the
uniform distribution on `{0,1}^m`.

## The number computed, and how it relates to the rational value

The paper's problem asks for the rational number `E = E_{u∼Π}[e_md(r(M ◦ u))]`.
For uniform `Π` on `{0,1}^m`, `E = (1/2^m) · Σ_{u ∈ {0,1}^m} e_md(r(M ◦ u))`, and every
`e_md(...)` is a natural number. `count r M` is defined as that sum `N = Σ_u e_md(r(M ◦ u))`,
so:

- `E = N / 2^m` and `N = 2^m · E`, where `m` is the number of columns of `M` (the length of a row).
- `m` is at most `size M`, so both directions only need to compute `2^m`, which has `m + 1`
  bits, and do one multiplication or division. Both run in polynomial time in the size of
  the instance.

## Declarations and what they formalize

- `Param`: the ranking function `r`, the only fixed part of the input that varies (the effect
  function is fixed to `e_md` by the theorem, so it is not a parameter). Constructors:
  `maxAsc` = `r^asc_Max`, `maxDsc` = `r^dsc_Max`, `sum` = `r_Sum`, `lex` = `r_Lex`
  (Section 2, "Ranking functions").
- `Instance`: the matrix `M` (Section 2, "Matrices and permutations"; Section 3, problem
  `EXP⟨r, e⟩`), as a list of rows, each row a list of `Bool` (`true` = 1, `false` = 0).
  The distribution `Π` is part of the paper's input, but Theorem 16 fixes it to the uniform
  distribution on `{0,1}^m`, which is determined by `M`, so it is not stored.
- `size`: the number of entries of `M` plus the number of rows plus one (one bit per entry,
  plus delimiters).
- `numCols`, `WellFormed`: the number `m` of columns (length of the first row, 0 if there are
  no rows), and the condition that all rows have length `m`.
- `bitToRat`, `weightRow`, `weightedRows`, `weightVector`: the matrix `M ◦ u = diag(u)·M`
  (Section 3, "Computing SHAP scores"), whose `j`th column is multiplied by `u_j`, with
  entries in `ℚ` as in the paper's `M_{n×m}` over the rationals.
- `rowSum`, `rowMax`: the scores Sum and Max of a row (Section 2).
- `lexLt`: the lexicographic order, left to right, each column ascending (lower numbers first)
  (Section 2).
- `ahead`: "row `s` is strictly before row `t`" for each ranking function: increasing Max for
  `r^asc_Max`, decreasing Max for `r^dsc_Max`, increasing Sum for `r_Sum`, lexicographic order
  for `r_Lex`.
- `precedes`: the order of the ranking with the paper's tie-breaking: rows that are tied
  (neither is strictly ahead) are ordered by increasing row index (Section 2, last paragraph
  of "Ranking functions").
- `rank r A i`: the permutation `r(A) ∈ S_n` given as the map row `i` ↦ its position
  `r(A)(i) ∈ [n]` (the paper's convention: `r(i) < r(j)` means row `i` precedes row `j`),
  computed as one plus the number of rows that precede row `i`.
- `maxDisplacement π₀ π`: `e_md(π) = max_{1≤i≤n} |π(i) − π₀(i)|` (Section 3, "Effect
  functions").
- `effect r M u`: `e_md(r(M ◦ u))` with `π₀ = r(M)`.
- `count r M`: `Σ_{u ∈ {0,1}^m} e_md(r(M ◦ u))`, i.e. `2^m · E_{u∼Π}[e_md(r(M ◦ u))]`
  (Section 3, problem `EXP⟨r, e⟩`, with `Π` uniform on `{0,1}^m`).

## Modeling choices

1. **`r_Sum` is ascending.** The paper says it writes `r_Sum` for `r^asc_Sum` (Section 2,
   "since `r^dsc_Sum` is equivalent"); we use increasing Sum.
2. **Original order.** In `EXP⟨r, e⟩` the input is `M` and `Π` with no reference weight
   vector, so the effect is measured against `π₀ = r(M)`, the ranking of the unweighted
   matrix (Section 3: "original order `π₀ := r(M)`"; Lemma 17 uses `d_md(r(M), r(M|_C))`).
   In the formalization this is `r(M ◦ (1,…,1))`, which is the same matrix.
3. **Entries in `{0,1}` as `Bool`.** The restriction on the entries is built into the type, so
   no entry can break it. The weights `u ∈ {0,1}^m` are enumerated as all functions
   `Fin m → Bool`, each with probability `2^{-m}`.
4. **Ragged input.** A list of rows whose lengths differ is not a matrix; `count` is `0` on
   it. A list with no rows is the matrix with `n = 0` rows, and `m` is taken to be 0 then. This
   makes no difference: with no rows, `e_md` is 0 for every `u`, so the expectation is 0 for
   every `m`.
5. **Permutations as position maps.** `r(A)` is represented by the map `i ↦ r(A)(i)` from row
   indices (0-based `Fin n` in Lean) to positions `1, …, n`, not by an `Equiv.Perm`. The
   strict order `precedes` is total on distinct rows, so this map is a bijection onto `[n]`.
   `e_md` only uses these positions.
6. **Max of an empty row.** Max over a row with no entries (only when `m = 0`) is `⊥`
   (`List.maximum`). All rows then have the same score and the ranking is the identity, which
   matches the paper's footnote 2 for the empty set of columns.
7. **`e_md` with `n = 0`.** The maximum over an empty set of rows is taken as `0`.
8. **Lexicographic comparison.** `lexLt` compares rows of the same length entry by entry. Two
   equal rows are tied and ordered by row index.
9. **Size.** Every entry is one bit, so the size is `n·m + n + 1` (entries plus delimiters).
   This is the textbook size `n·m` of an `n × m` 0/1 matrix plus the cost of the delimiters,
   which also counts matrices with empty rows.
