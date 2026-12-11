# Notes on `Problem.lean`

Paper: Standke, Tziavelis, Gatterbauer, Kimelfeld, *The Importance of Parameters in Ranking
Functions*, ICDT 2026. Result: Theorem 12, first claim, with `k` a parameter: for
`r ∈ {r^asc_Max, r_Sum, r_Lex}`, the problem `EXP⟨r, e^k_top⟩` with `k` fixed, restricted to
matrices with entries in `{0, 1}` and to the uniform distribution `Π` on `{0, 1}^m`.
The statement of Theorem 12 is the same in the published version and in the full version
(Section 5.2, and Appendix B.2 of the full version).

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `RankingFunction` (`maxAsc`, `sum`, `lex`) | the ranking functions `r^asc_Max`, `r_Sum`, `r_Lex` of Section 2 ("Ranking functions"). `r_Sum` stands for `r^asc_Sum` (the paper: "we simply write `r_Sum` as standing for `r^asc_Sum`"). Lex is "left to right", each column ascending ("lower numbers precede higher numbers"). |
| `QMatrix` | `M_{n×m}`, matrices over ℚ, as a list of rows. |
| `RankingFunction.strictlyBefore` | the order that defines each ranking before tie-breaking: increasing maximum, increasing sum, lexicographic order. |
| `precedes` | the ranking order with the tie-breaking of Section 2: "if the rows `i` and `i'` are tied by the ordering and `i < i'`, then we give precedence to the `i`-th row". |
| `ranking r M` | the permutation `r(M) ∈ S_n`, as the map `π` sending a row to its position (`π(i) < π(j)` means row `i` precedes row `j`, Section 2). The position of a row is one plus the number of rows that precede it; since `precedes` is a strict total order on row indices, this is a bijection onto `{1, …, n}`. |
| `weighted M u` | `M ∘ u = diag(u)·M`: the `j`-th column multiplied by `u_j` (Section 3, "Computing SHAP scores"). |
| `topMembership` | `e^k_top(i, π) := 1_{π(i) ≤ k} − 1_{π₀(i) ≤ k}` (Section 3, "Effect functions"), with `π₀ = r(M)` the original order ("We are given a matrix `M` and a ranking function `r` with original order `π₀ := r(M)`"). |
| `Param` | the fixed part: the ranking function `r` (one of the three) and `k ≥ 1` (`ℕ+`). The effect function is `e^k_top` for this fixed `k`. |
| `Instance` | the input of `EXP⟨r, e⟩` (Section 3: "Input: Matrix `M` and distribution `Π`"), plus the row number `i`, since `e^k_top` is a local effect ("when the effect function `e` is local, the input also includes the row number `i`"); `k` is not in the input since it is fixed ("unless we explicitly state that `k` is assumed to be fixed"). |
| `Instance.valid` | well-formedness: all rows have `m` entries, `1 ≤ i ≤ n`. |
| `effect` | `e^k_top(i, r(M ∘ u))` for `u ∈ {0, 1}^m`. |
| `expectedEffect` | `E_{u∼Π}[e^k_top(i, r(M ∘ u))]`, the goal of `EXP⟨r, e⟩`, for `Π` uniform on `{0, 1}^m`. |
| `size` | the size of the input, see below. |
| `count` | the natural number that encodes the rational value, see below. |

## From the rational value to a natural number

The value of `EXP⟨r, e^k_top⟩` on an instance is the rational `E = E_{u∼Π}[e^k_top(i, r(M ∘ u))]`.
Since `e^k_top ∈ {−1, 0, 1}` and `Π` is uniform on `{0, 1}^m`, the number

`count = ∑_{u ∈ {0,1}^m} (1 + e^k_top(i, r(M ∘ u))) = 2^m · (E + 1)`

is a natural number. The transformations are

- `E = count / 2^m − 1`, and
- `count = 2^m · (E + 1)`,

both computable in polynomial time from the instance (they only need `m`, the number of columns,
which is at most the size of the instance). The identity `count = 2^m · (E + 1)` on well-formed
instances is proved in `Problem.lean` as `count_eq` (a sanity check of the encoding, not a
statement of the result).

## Modeling choices

- **Entries in `{0, 1}`.** The matrix is a list of rows of `Bool` (`true` = 1, `false` = 0), so
  the restriction of the result to entries in `{0, 1}` is built into the type. For the ranking,
  the entries are converted to the rationals `0` and `1` (`Instance.qmatrix`), and the ranking
  functions are defined on general rational matrices.
- **The distribution `Π`.** The result restricts `Π` to the uniform distribution on `{0, 1}^m`,
  which is determined by `m`; it is therefore not stored in the instance. Its encoding (a list of
  value–probability pairs per column, Section 3) still counts in `size`.
- **Number of columns.** `m` is the length of the first row; a matrix whose rows do not all
  have length `m` is ill-formed. Since a valid instance has `1 ≤ i ≤ n`, it has at least one row,
  so `m` is well defined there. `m = 0` is allowed: then `{0,1}^0` has a single element and all
  rows are tied (footnote 2 of the paper: on no columns the ranking is the identity).
- **Ill-formed instances.** When rows have different lengths or the row number `i` is not in
  `{1, …, n}`, `count` is `0`. On a well-formed instance `count ≥ 1`, since the weight vector
  `u = (1, …, 1)` gives `M ∘ u = M`, hence effect `0` and a summand `1`; so `0` only marks
  ill-formed inputs.
- **Row indexing.** The row number `i` of the instance is counted from `1` as in the paper;
  internally rows are indexed from `0` (row `i` of the paper is the list entry `i − 1`).
  Positions `π(i)` are in `{1, …, n}` as in the paper.
- **Ties.** Two rows are tied when neither comes strictly before the other: equal maximum for
  Max, equal sum for Sum, equal rows for Lex (rows of a well-formed instance have equal length).
  Ties are broken by row index, the smaller index first.
- **Maximum of an empty row.** `r^asc_Max` compares `List.maximum` (values in `WithBot ℚ`, the
  empty row having maximum `⊥`). This only matters for `m = 0`, where all rows are empty and
  tied, so the ranking is the identity as the paper requires.
- **Lexicographic order.** `List.Lex (· < ·)` on the rows; for rows of equal length this is the
  usual left-to-right lexicographic order with each column ascending.
- **`k` versus `n`.** No relation between `k` and `n` is required: the paper does not impose
  one, and `e^k_top` is defined for every `k`.
- **Size.** `size = (number of entries of M) + n + 2·m + (binary length of i) + 1`: one symbol per
  `{0, 1}` entry (in the paper's encoding of a number as a pair of binary integers, `0` and `1`
  have constant size), one separator per row, two value–probability pairs of constant size per
  column for the encoding of `Π` (`(0, 1/2)` and `(1, 1/2)`), and the binary length
  (`Nat.size`) of the row number `i`. The fixed part (`r`, `k`) is not measured.
