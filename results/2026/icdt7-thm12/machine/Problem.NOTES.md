# Notes on `Problem.lean`

Paper: Standke, Tziavelis, Gatterbauer, Kimelfeld, *The Importance of Parameters in Ranking
Functions* (full version, arXiv:2601.06001). Formalized: the problems `EXP⟨r, e^k_top⟩` of
Theorem 12, in the form shared by all its claims. That form is: `r` is fixed and is one of
`r^asc_Max, r^dsc_Max, r_Sum, r_Lex`; `k` is part of the input; the entries of `M` are in `{0, 1}`;
and `Π` is the uniform distribution on `{0, 1}^m`.

## Declarations and the paper's definitions they formalize

| Lean | Paper |
|---|---|
| `Param` | The fixed ranking function `r`. Constructors: `maxAsc` = `r^asc_Max`, `maxDsc` = `r^dsc_Max`, `sum` = `r_Sum` (which the paper says stands for `r^asc_Sum`, Sec. 2 "Ranking functions"), `lex` = `r_Lex`. |
| `Instance` | Input of `EXP⟨r, e⟩` (Sec. 3): matrix `M` and distribution `Π`, plus the row number `i` (input when `e` is local) and `k` (input for top-`k` membership, "unless we explicitly state that k is assumed to be fixed"). |
| `size` | Size of the encoding of an instance (see below). |
| `rowMax`, `rowSum`, `lexLt` | The scores Max and Sum of a row, and the lexicographic order "left to right", with each column ascending (Sec. 2). |
| `precedes` | The order of rows in `r(M)`. Ascending order: lower score first. Descending order: higher score first. Lex: lexicographically smaller first. Ties are broken by row index, smaller index first (Sec. 2, "tie-breaking"). |
| `rankPos` | The permutation `π = r(M) ∈ Sₙ`, where `π(a)` is the position (1-based) of row `a`. It is computed as 1 + the number of rows that precede `a`. |
| `weighted` | `M ∘ u`: column `j` multiplied by `u_j` (Sec. 3, "Computing SHAP scores"). |
| `topKMembership` | `e^k_top(i, π) := 1_{π(i) ≤ k} − 1_{π₀(i) ≤ k}` (Sec. 3, local perspective). |
| `matrix`, `weightVec` | The `{0,1}` matrix and the weight vector `u ∈ {0,1}^m`, both viewed as rational data. |
| `WellFormed` | The conditions on the input (see below). |
| `expectedTopK` | Goal of `EXP⟨r, e^k_top⟩`: `E_{u∼Π}[e^k_top(i, r(M ∘ u))]` with `π₀ := r(M)` (Sec. 3, "Effect functions": "original order π₀ := r(M)"), and `Π` uniform on `{0,1}^m`, i.e. weight `1/2^m` per `u`. |
| `count` | The natural number that the problem computes (see below). |
| `expectedTopK_eq` | Proved lemma giving the transformation between `count` and the paper's rational value. |

## The natural number and the transformation

Let `N = count r I` be the number of `u ∈ {0,1}^m` such that row `i` has position `≤ k` in
`r(M ∘ u)`. For a well-formed instance, `expectedTopK_eq` proves:

    E_{u∼Π}[e^k_top(i, r(M ∘ u))] = N / 2^m − 1_{π₀(i) ≤ k},   where π₀ = r(M).

- **From N to E:** compute `π₀(i)` by ranking the rows of `M` (polynomial time) and evaluate the
  right-hand side.
- **From E to N:** `N = 2^m · (E + 1_{π₀(i) ≤ k})`.

Both directions are polynomial-time computable from the instance. `m` is part of the instance and
counts in unary in the size, so `2^m` has polynomially many bits.

## Modeling choices

1. **Entries of `M`.** The paper restricts the entries to `{0, 1}`. They are stored as `Bool`
   (`false` = 0, `true` = 1), so the restriction is enforced by the type. For the ranking
   functions they are turned into the rationals 0 and 1. The ranking functions are defined for
   arbitrary rational matrices, as in the paper, and then applied to these matrices.
2. **Matrix layout.** `M` is a list of rows, each row a list of entries. The number of columns
   `m` is stored explicitly in `numCols`, because it determines `Π` and must be known even when
   `n = 0`. If some row does not have length `m`, `count` (and `expectedTopK`) is 0.
3. **Distribution `Π`.** The result fixes `Π` to the uniform distribution on `{0,1}^m`, so `Π`
   is completely determined by `m`. It is therefore not stored as a separate list of
   value–probability pairs. `weightVec` turns each `u : Fin m → Bool` into a weight vector in
   `{0,1}^m`, and `expectedTopK` gives each `u` the weight `1/2^m`.
4. **Row number `i`.** It is 1-based, as in the paper (`[n] = {1,…,n}`). If `i = 0` or `i > n`,
   `count` is 0. Internally, row `i` is `Fin` index `i − 1`.
5. **`k`.** It is any natural number, including `k = 0` and `k > n`; the paper only says
   `k ∈ ℕ`. No restriction is imposed.
6. **Positions.** `π(a) ∈ {1,…,n}`. `π(a) < π(b)` means row `a` precedes row `b`, matching the
   paper's convention `r(i) < r(j)` ("the ith row precedes the jth row").
7. **Max of an empty row** (`m = 0`). The paper leaves this open, and its footnote 2 says the
   value does not matter when all rows are identical. `rowMax` is a maximum in `WithBot ℚ` and
   gives `⊥` for an empty row. In that case all rows tie, and the ranking is by index.
8. **Lexicographic order.** Row `v` is before row `w` if, at the first column `j` where they
   differ, `v_j < w_j`. Each column is ascending ("lower numbers precede higher numbers"), and
   columns are compared left to right. Equal rows are ordered by index.
9. **Size.** `size` is the sum of:
   - `m`: the number of columns and the representation of `Π`, which takes Θ(m) symbols since
     it has two value–probability pairs of constant size per column;
   - one unit per matrix entry (one bit each) plus one per row;
   - the binary lengths (`Nat.size`) of `i` and `k`. The paper gives numbers in binary and does
     not say `k` is in unary.
