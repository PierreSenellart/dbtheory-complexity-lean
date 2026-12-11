# Notes on `Spec.lean`

`Spec.lean` states Theorem 12 of Standke, Tziavelis, Gatterbauer and Kimelfeld, *The Importance
of Parameters in Ranking Functions*. It uses the form that all the theorem's claims share:

- the ranking function `q : Problem.Param` is fixed;
- `k` is part of the input;
- the entries of `M` are in `{0, 1}`;
- `Π` is uniform on `{0, 1}^m`.

The statement is

    def MainStatement : Prop :=
      ∀ q, Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)

It says that for each of the four ranking functions, the counting problem `Problem.count q` is
#P-hard under metric (one-query) reductions. Instances are encoded by `Spec.enc`. Answers are
encoded in binary by `encNat`, the library's little-endian encoding of natural numbers.

`MainStatement` is not proved and is not assumed anywhere.

## The encoding `Spec.enc`

`enc` is the composition of two maps:

1. **`toTuple`**, the equivalence `Problem.Instance ≃ ℕ × List (List Bool) × ℕ × ℕ`. It sends
   an instance to its fields in declaration order: `(numCols, rows, row, k)`.
2. **`encTuple`**, built only from the library's standard encodings:

       encPair encUnary (encPair (encList encBits) (encPair encNat encNat))

   It encodes the components as follows:
   - **`numCols` (`m`)** in unary (`encUnary`: `m` ones);
   - **`rows`**, the matrix, as the list of its rows (`encList`). Each row is the list of its
     bits (`encBits`: the bit string itself, `true` = 1, `false` = 0);
   - **`row` (`i`)** in binary (`encNat`, least significant bit first);
   - **`k`** in binary (`encNat`).

   `encPair` frames its first component and then appends the second. `encList` frames every
   element and concatenates them. The library's framing (`frame`) writes each bit `b` as
   `true, b` and ends with `false`, so the encoding decodes uniquely. Injectivity comes from the
   library's `encPair` and `encList` embeddings.

`enc` is computable: it is a composition of computable library definitions and is compiled by the
check.

### Choices and their reasons

- **Unary `m`.** `Problem.size` counts `m` in unary. That size accounts for the paper's explicit
  input distribution `Π`, which takes Θ(m) symbols: two value–probability pairs per column.
  A binary `m` would make `size_le_enc` false. For example, with no rows, `size = m + …` while
  the encoding would have only `O(log m)` bits. In unary the encoding length and `size` are
  linearly related.
- **`m` stored separately from the rows.** The encoding keeps `m` even when there are no rows,
  and keeps it when rows have the wrong length. `Problem.Instance` contains such ill-formed
  values, `count` gives them 0, and `enc` still has to be injective on them.
- **Binary `i` and `k`.** This matches `Problem.size` (`Nat.size`, the binary length) and the
  paper's binary numbers. `k` is not in unary.
- **Library encodings** (`encPair`, `encList`, `encBits`, `encUnary`, `encNat`). They were
  chosen so that the library's polynomial-time API (`fun_prop`/`polytime` rules for pairs,
  lists and numbers) applies to this encoding directly. No ad hoc bit format was introduced.
- **Answer encoding.** `count` is a natural number and is encoded in binary by `encNat`, as
  required by the given form of `MainStatement`.

## Size bounds

`Spec.length_enc` computes the exact length:

    |enc I| = (2m + 1) + (2·Σ_t (2|t| + 1) + 1) + (2·size(i) + 1) + size(k)

Here `size` is `Nat.size`, the bit length. Since `Σ_t (|t| + 1) ≤ Σ_t (2|t| + 1) ≤ 2·Σ_t (|t| + 1)`
(lemma `sum_rows_le`):

- `enc_length_le` holds with `c = 4`, `d = 1`: `|enc I| ≤ 4·(size I + 1)`.
- `size_le_enc` holds with `c = 1`, `d = 1`: `size I ≤ |enc I| + 1`.

Both are proved in full and use only the standard axioms.

## The natural number and the paper's rational value

The paper's problem `EXP⟨r, e^k_top⟩` outputs the rational number

    E = E_{u∼Π}[e^k_top(i, r(M ∘ u))]

`Problem.count` is the number `N` of `u ∈ {0,1}^m` that put row `i` at a position `≤ k` in
`r(M ∘ u)`. By `Problem.expectedTopK_eq`:

    E = N / 2^m − 1_{π₀(i) ≤ k}        N = 2^m · (E + 1_{π₀(i) ≤ k})

Both directions are polynomial-time computable from the instance (Problem.NOTES.md). So computing
`N` and computing `E` are equivalent up to this transformation.

## Notion of hardness

The paper defines FP^#P-hardness with polynomial-time Turing reductions from every function in
FP^#P. The given statement uses the library's `SharpPMetricHard`: every #P function, under any
encoding of its instances, reduces to `count q` with one query. The query map is polynomial-time
with respect to `enc` (`MetricReducible`), and so is the recovery map, which reads the input and
the answer encoded by `encNat`. That form is fixed by the task.

The statement is made for all four values of `q`. With `k` part of the input this matches the
theorem: the claim for `r^dsc_Max` is made exactly when `k` is part of the input.
