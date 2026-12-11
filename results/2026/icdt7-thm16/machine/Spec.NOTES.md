# Notes on `Spec.lean`

`Spec.lean` states Theorem 16 of *The Importance of Parameters in Ranking Functions*
(Standke, Tziavelis, Gatterbauer, Kimelfeld) for the problems `Problem.count q` defined in
`Problem.lean`, one for each ranking function `q : Problem.Param`
(`r^asc_Max`, `r^dsc_Max`, `r_Sum`, `r_Lex`).

## The statement

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)
```

For every ranking function `q`, every function in #P (with any encoding of its instances)
reduces to `Problem.count q` by a metric reduction (Krentel): a polynomial-time query map to a
0/1 matrix, one evaluation of `Problem.count q`, and a polynomial-time recovery map that reads
the original input and the answer. Polynomial time is measured on the library's multi-tape
Turing machines, on the bit-string encodings `Spec.enc` (instances) and `encNat` (answers).

### Which number is computed

The paper's `EXP⟨r, e_md⟩` asks for the rational `E = E_{u∼Π}[e_md(r(M ◦ u))]`. With `Π`
uniform on `{0,1}^m`, `Problem.count q M = 2^m · E` is a natural number (see
`Problem.NOTES.md`): `E = count / 2^m` and `count = 2^m · E`, where `m ≤ size M` is the
number of columns, so both directions are polynomial-time. `count` is used as the value of
the problem, encoded in binary.

### Hardness notion

The paper says "FP^#P-hard", i.e. hard for #P under polynomial-time Turing (oracle)
reductions. The library's `SharpPMetricHard` is hardness under one-query (metric) reductions,
which is a strengthening of that notion; the form of the statement is the one fixed by the
task.

## The encoding `Spec.enc`

`Spec.enc` is the library's dense encoding of Boolean tables,
`Cslib.Complexity.encBoolTable = encList (encList encBool)` (the encoding used for the 0/1
permanent in Valiant's theorem):

- a bit `b` is encoded as `[b]` (`encBool`);
- a row `[b₁, …, b_k]` is encoded as `frame [b₁] ++ … ++ frame [b_k]`, where
  `frame w` writes each bit `x` of `w` as `true, x` and ends with `false`; so each entry costs
  3 bits;
- the matrix `[row₁, …, row_n]` is encoded as `frame (row₁ code) ++ … ++ frame (row_n code)`.

It is injective (a library `Function.Embedding`) and computable (a plain recursive definition;
the check compiles it).

Choices:

1. **Reuse of a library encoding.** Using `encBoolTable` gives an encoding that the library's
   polynomial-time machinery (`ListEncoding` instances for `encList` and `encBool`) already
   supports, and that is the standard dense encoding of a 0/1 matrix row by row.
2. **No separate encoding of `Π`.** Following `Problem.lean`, the distribution is determined by
   the number of columns of `M`, so only `M` is encoded.
3. **Ragged lists of rows** (rows of different lengths) are encoded like any other list of rows;
   the encoding is defined on all of `Problem.Instance = List (List Bool)`, not only on
   matrices. `Problem.count` is `0` on them, as fixed in `Problem.lean`.
4. **Rows and columns are not given separately.** `n` and `m` are read off the framing; no
   dimension header is written.

## Length bounds

`Spec.enc_length` proves that the encoding of `M` has length exactly
`Σ_rows (6 · k + 1)` (where `k` is the row length), i.e. `6 · (#entries) + (#rows)`. Since
`Problem.size M = Σ_rows (k + 1) + 1 = #entries + #rows + 1`:

- `enc_length_le`: `(enc M).length ≤ 6 · (size M + 1)` (constants `c = 6`, `d = 1`);
- `size_le_enc`: `size M ≤ (enc M).length + 1` (constants `c = 1`, `d = 1`).

Both are proved in full; they use only `propext` and `Quot.sound`.
