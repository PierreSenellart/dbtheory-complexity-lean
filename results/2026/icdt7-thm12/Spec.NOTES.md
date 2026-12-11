# Notes on `Spec.lean`

`Spec.lean` states Theorem 12 of Standke, Tziavelis, Gatterbauer, Kimelfeld, *The Importance of
Parameters in Ranking Functions*, with the `DescriptiveComplexity` library. It covers the form
that all the theorem's claims share:

- the ranking function `q : Problem.Param` is fixed, and is one of `r^asc_Max`, `r^dsc_Max`,
  `r_Sum`, `r_Lex`;
- `k` is part of the input;
- the entries of the matrix are in `{0, 1}`;
- the distribution is uniform on `{0, 1}^m`.

The problem is the natural number `Problem.count q`: the number of `u ∈ {0, 1}^m` such that row
`i` is at position at most `k` in `r(M ∘ u)`. It determines the rational value of
`EXP⟨r, e^k_top⟩` and is determined by it. The transformation is computable in polynomial time
and is given in `Problem.NOTES.md` (lemma `Problem.expectedTopK_eq`).

## Declarations

| Lean | Content |
|---|---|
| `Language.rankMatrix`, `Spec.L q` | The vocabulary (below). It is the same for every `q`, and `L q` is an `abbrev` for it. |
| `Spec.problem q` | The counting problem on structures, `countOn q`. It is proved invariant under isomorphism (`countOn_iso`). |
| `Spec.wfSentence q`, `Spec.wellFormed q` | The well-formedness sentence, the same for every `q`, and the decision problem it defines. |
| `Spec.encoding q`, `Spec.encoding_size q` | The encoding of `Problem.Instance`. Its `size` is `Problem.size` by `rfl`. |
| `Spec.faithful q` | `CountFaithful` for `(problem q).restrict (wfSentence q)`. |
| `Spec.decoding q` | The `CountDecoding` for `wellFormed q`. |
| `MainStatement` | Exactly the requested definition: `∀ q, SharpP.OneCallHard ((problem q).restrict (wfSentence q))`. It is neither proved nor assumed. |

## The vocabulary

The vocabulary is declared with the library's `fo_language` command, with prefix `rm`:

| Symbol | Arity | Meaning |
|---|---|---|
| `col` | 1 | the element is a column of `M` |
| `row` | 1 | the element is a row of `M` |
| `kmark` | 1 | the element is one of the marked elements; their number is `k` (unary) |
| `sel` | 1 | the element is the row `i` of the effect `e^k_top(i, ·)` |
| `one` | 2 | `one(r, c)`: the entry of row `r` in column `c` is `1` (the absent pairs are the `0` entries) |
| `rowLt` | 2 | strict linear order of the rows: the row numbering, used for tie-breaking |
| `colLt` | 2 | strict linear order of the columns, read by `r_Lex` ("left to right") |

Choices:

- **Every number is a set.** `m` and `n` are the numbers of `col` and `row` elements, and `k` is
  the number of `kmark` elements. The row number `i` is not written as a number: it is a pointer,
  the unique `sel` element, which is a row. Its value is its position in `rowLt` plus 1, because
  `Problem` numbers rows from 1.
- **The row order is part of the instance.** Ties are broken by row index, so the problem depends
  on the numbering of the rows. The numbering is given by `rowLt`.
- **The column order is part of the instance for all four ranking functions.** Only `r_Lex`
  reads it: the count for `r^asc_Max`, `r^dsc_Max`, `r_Sum` ignores `colLt`. It is kept for
  these three anyway, so that the vocabulary, the encoding and the well-formedness sentence are
  the same for all `q`. `Problem.Instance` orders its columns too, so the encoding writes that
  order out.
- **The weight vector `u ∈ {0, 1}^m` is a set of columns:** the columns of weight 1.

## The counting problem `problem q` (`countOn q`)

On a structure `A`, `countOn q A` counts the sets `U` of columns (`Nat.card` of a subtype of
`Set A`) for which the following holds. There is a `sel` element `s` with `pos q U s ≤` the number
of `kmark` elements. Here `pos q U a` is 1 plus the number of rows `b` with `Prec q U b a`.

The weighted entry `WOne U r c` holds when `one(r, c)` holds and `c ∈ U`, matching
`(M ∘ u)(r, c) = M(r, c) · u(c) ∈ {0, 1}`. `Prec q U b a` means that row `b` comes before row `a`
in `r(M ∘ u)`:

- **`r^asc_Max`, `r^dsc_Max`:** the maximum of a weighted row is 1 if it has an entry 1
  (`HasOne`) and 0 otherwise. If there are no columns (`m = 0`), `Problem.rowMax` is `⊥` for every
  row, and `HasOne` is false for every row. Either way all rows tie, so both give the same order.
  - Ascending: `b` comes before `a` if `b`'s maximum is 0 and `a`'s is 1, or if the maxima are
    equal and `rowLt(b, a)`.
  - Descending: the same with 1 and 0 swapped.
- **`r_Sum`** (ascending): the sum of a weighted row is its number of entries 1, which is a
  natural number. `b` comes before `a` if its sum is smaller, or if the sums are equal and
  `rowLt(b, a)`.
- **`r_Lex`:** `b` comes before `a` if, at the first column in the `colLt` order where the two
  weighted rows differ, `b` has 0 and `a` has 1. If the weighted rows are equal, `b` comes before
  `a` when `rowLt(b, a)`.

These are the ranking functions of `Problem.precedes`, specialized to `{0, 1}` matrices. The
lemma `Data.prec_set` proves that they agree on concrete structures, and `Data.countOn_eq` that
the counts agree. On structures that are not well formed, `countOn` is some number, but
`problem q` is only used through `(problem q).restrict (wfSentence q)`, which is 0 on them.

## The well-formedness sentence

`wfSentence q` is the conjunction of eleven first-order sentences, written with the library's
`fo%` syntax. `realize_wfSentence` proves it equivalent to the proposition `WF`:

1. every element has exactly one of the sorts `col`, `row`, `kmark`;
2. `one(x, y)` implies that `x` is a row and `y` a column;
3. `rowLt` relates rows only, and is irreflexive, transitive and total on rows (a strict
   linear order of the rows);
4. the same as 3 for `colLt` and the columns;
5. exactly one element is `sel`, and it is a row.

`sel` is required, so a well-formed structure has at least one row. This matches
`Problem.WellFormed`, which requires `1 ≤ i ≤ n`. A structure with no column is well formed
(`m = 0`), as is one with no marked element (`k = 0`).

## The encoding

`encoding q` maps an instance `I` to the concrete structure `encData I`, through the generic
family `Data` of concrete structures:

- **Universe:** `Fin m ⊕ Fin n ⊕ Fin kk ⊕ Fin junk`. In order: the columns, the rows, the marked
  elements, and elements of no sort.
- **`m` and `n`:** `m = I.numCols` and `n = I.rows.length`.
- **Entries:** `one(row a, col j)` holds when `(I.rows.get a).getD j false` is true.
- **Orders:** `rowLt` and `colLt` are the order of the indices.
- **`sel`:** marks the row of index `I.row - 1`.
- **Marked elements:** `kk = capK I = min I.k (Problem.size I)`.
- **No-sort elements:** `junk = junkOf I`, which is 0 if `I` is well formed and
  `Problem.size I + 1` otherwise.

The relations are computed by `Data.relBool`, a plain function defined by pattern matching. The
encoder is computable, which `scripts/CheckSpec.lean` checks by compiling it.

### Capping `k`, and why `k` is written in unary

`k` is written in unary, as the number of `kmark` elements. In `Problem.size` it counts by its
binary length `Nat.size k`, so writing it in unary as is would break the `card_le` bound: `k` can
be exponential in the size. The encoder therefore first caps it at `Problem.size I`. This is
polynomial in the size and does not change the answer:

- In a well-formed instance, a position `p` is at most `n + 1 ≤ Problem.size I`. Indeed
  `Problem.size I ≥ Σ(len + 1) + Nat.size i ≥ n + 1`, because `i ≥ 1`. Hence
  `p ≤ k ↔ p ≤ min k (size I)`: this is the hypothesis `hk` of `count_eq`, discharged in
  `faithful`.
- The cap keeps enough elements for `le_card`: `Nat.size k ≤ k` and `Nat.size k ≤ size I`, so
  `Nat.size k ≤ min k (size I)`. The binary length of `k` is accounted for by the marked elements.

The cap applies to every instance, not only when `k > n`. The other numbers of the instance
are `m`, `n` and `i`:

- `m` and `n` are counted in unary in `Problem.size`.
- `i` is a pointer. In a well-formed instance, `Nat.size i ≤ i ≤ n`, so its binary length is
  covered by the rows.

None of them needs a cap.

### Instances that are not well formed

`Encoding` is total, so instances that are not well formed (a row of length `≠ m`, or `i ∉ [1, n]`)
are encoded too. They get `Problem.size I + 1` elements of no sort, which:

- break the sort condition, so the structure does not satisfy `wfSentence`. The restricted count
  is 0, which is `Problem.count` on such an instance (`Data.not_wf_of`, used in `faithful`);
- keep `le_card` true on them. Without them, an instance with very long rows and `m = 0` would
  have a structure much smaller than its size, because `one` only records entries at positions
  `< m`.

On well-formed instances there are no such elements, and the structure satisfies the sentence
(`Data.wf_of`).

### Size bounds

`card (encData I) = m + n + min(k, size) + junk`.

- **`card_le`** (`c = 4`, `d = 1`): `m ≤ size`, `n ≤ Σ(len + 1) ≤ size`, `min(k, size) ≤ size`,
  and `junk ≤ size + 1`.
- **`le_card`** (`c = 2`, `d = 2`):
  - Well-formed: `size = m + n(m + 1) + Nat.size i + Nat.size k`, with `Nat.size i ≤ n` and
    `Nat.size k ≤ min(k, size)`. So `size ≤ card + (card + 1)² ≤ 2(card + 1)²`.
  - Not well formed: `size < junk ≤ card`.

## Faithfulness

`faithful q` is proved in full. On a well-formed instance:

- the encoded structure satisfies the sentence;
- `count_eq` identifies `Problem.count q I` with `countOn q` of the structure. It goes through the
  bijection between sets of columns and `u : Fin m → Bool`, and through the agreement of
  `Prec` with `Problem.precedes` for each of the four ranking functions:
  - `rowMax` of a `{0, 1}` row, including the `⊥` case `m = 0`;
  - `rowSum` as a number of entries;
  - `lexLt` at the first differing column.

On an instance that is not well formed, both sides are 0.

## The decoder

`decode S` checks `WF` on the presented structure. `WF` is decidable there: it quantifies over
`Fin S.card`, and the relations are Boolean. If `WF` holds, `decode` returns `decodeInst S`:

- `numCols` is the number of columns.
- `rows`: the row of index `a` is the row element with `a` rows before it in `rowLt`. Its
  `j`-th entry is the `one` fact with the column that has `j` columns before it in `colLt`. The
  rows are built with `List.ofFn`, so they all have length `numCols`.
- `row` is 1 plus the number of rows before the `sel` element.
- `k` is the number of marked elements, exactly. There is no cap: any number of marks decodes.

The decoder is a plain `def` and computable. On small instances (tested with `#eval`, not part of
the project), decoding the encoding returns the instance, also when the elements of the
presentation are permuted. An instance that is not well formed decodes to `none`, the counts of
the four ranking functions agree, and a huge `k` comes back capped at the size.

Soundness (`decode_sound`) goes through an isomorphism `phiIso` between the presented structure
and the concrete structure `decData S`, which is `dataOf (decodeInst S) (nK S) 0`, with no cap.
The isomorphism sends each element to its rank among the elements of its sort: rows by `rowLt`,
columns by `colLt`, and marked elements by the order of `Fin S.card`. Then
`Problem.count q (decodeInst S) = countOn q (decData S).Univ` (`count_eq`, with `k` equal to the
number of marks), which equals `countOn q (Fin S.card)` by invariance under isomorphism.
Totality: a well-formed presentation satisfies `WF`, so `decode` returns `some`.

## Axioms

`scripts/check.sh` reports that `MainStatement`, `encoding_size`, `faithful` and `decoding` depend
only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no new axiom.
