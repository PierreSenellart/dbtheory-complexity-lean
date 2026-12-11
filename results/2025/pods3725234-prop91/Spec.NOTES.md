# Notes on Spec.lean

`Spec.lean` states Proposition 9.1 of the full version (“p-BMCF is NP-complete, for every
p ⩾ 0”) with the DescriptiveComplexity library. The problem itself (`Problem.Instance`,
`Problem.size`, `Problem.IsYes`) is the one of `Problem.lean`; see `Problem.NOTES.md`. The fixed
part `q : Problem.Param` is the integer p.

## Vocabulary (`Language.bmcf`, `Spec.L q`)

One relational vocabulary, the same for every p (`Spec.L q` ignores `q`):

| symbol | arity | meaning |
| --- | --- | --- |
| `row` | 1 | the element is a row of the matrix |
| `col` | 1 | the element is a column of the matrix |
| `cell` | 2 | row `r` has an entry in column `c` |
| `one` | 2 | the entry of row `r` in column `c` is 1 |
| `inRange` | 1 | the column has an index below the declared number of columns n |
| `budget` | 1 | a unit counted positively in ℓ |
| `neg` | 1 | a unit counted negatively in ℓ |

Elements that are neither rows nor columns are “spare” elements; they carry `budget` and `neg`.

## The problem on structures (`Spec.problem q`, `Spec.Holds`)

On a structure `A`:

- the rows are `{x | row x}`, the columns `{x | col x}`, and n is the number of columns;
- ℓ (`Spec.ellVal`) is `#budget − #neg`, an integer written in unary as the difference of the
  sizes of two marked sets;
- after flipping the columns of a set `T`, the entry of row `r` in column `c` is 1 iff exactly
  one of `one(r, c)` and `c ∈ T` holds (`Spec.FlippedOne`); the weight of a row is the number of
  columns where this holds (`Spec.weight`); a row is light when `weight + 1 ≤ |T|`
  (`Spec.lightRows`), i.e., weight ⩽ |T| − 1 without truncated subtraction;
- `Holds p A` is: `A` is finite, `ℓ ≤ n`, and there is a set `T` of columns with `|T| ≤ ℓ` and
  `#rows ≤ #light rows + p` (“at least m − p rows”, again without truncation).

This is the paper's definition read on the structure; it uses neither `cell` nor `inRange`:
on well-formed structures, every row has an entry in every column, and the number of columns
is the declared n. Cardinalities are `Set.ncard`, hence the explicit `Finite A` conjunct.
Isomorphism invariance is proved by transporting each cardinality along the isomorphism.

## Well-formedness (`Spec.wfSentence q`, `Spec.wellFormed q`)

A single first-order sentence, the conjunction of (spelled out as `Spec.WF`, and proved
equivalent to the sentence):

1. no element is both a row and a column;
2. `cell(x, y)` implies that `x` is a row and `y` a column;
3. `one(x, y)` implies that `x` is a row and `y` a column;
4. `inRange(x)` implies that `x` is a column;
5. a `budget` element is neither a row nor a column;
6. a `neg` element is neither a row nor a column;
7. **rectangularity**: every row has an entry (`cell`) in every column;
8. **declared dimension**: every column is `inRange`;
9. there are not both a `budget` and a `neg` element;
10. there is at most one `neg` element.

So on a well-formed structure the matrix is rectangular with as many columns as declared, and
ℓ is a natural number (no `neg` element) or −1 (one `neg` element and no `budget` element).
Conditions 7 and 8 are what exclude the encodings of concrete instances whose rows do not all
have length n (see below); conditions 1–6, 9, 10 make the well-formed structures exactly the
ones of the shape the encoder produces.

## The encoding (`Spec.encoding q`)

The declared size is exactly `Problem.size` (`Spec.encoding_size` is `rfl`). For an instance
`I = (n, rows, ℓ)` with m = `rows.length`, let

- `maxLen` = the length of the longest row (0 if there is none);
- `n' = capCols I = min(n, size I)`, the number of columns capped by the size of the instance;
- `c = numColsEnc I = max(maxLen, n')`, the number of column elements;
- `b = budgetEnc I` = 0 if ℓ < 0; `min(ℓ, n')` if 0 ⩽ ℓ ⩽ n; `n' + 1` if ℓ > n;
- `s = numSpare I = Nat.size n + intBits ℓ + b`, the number of spare elements.

The universe is `Fin m ⊕ Fin c ⊕ Fin s` (rows, columns, spares), and the relations
(`Spec.encRel`, a computable `Bool`-valued function) are:

- `row` on `inl i`, `col` on `inr (inl j)`;
- `cell(inl i, inr (inl j))` iff `j < length(rows[i])`, and `one(inl i, inr (inl j))` iff the
  `j`-th Boolean of row `i` is `true` (`getD j false`, so `false` beyond the row's end);
- `inRange(inr (inl j))` iff `j < n`;
- `budget(inr (inr k))` iff `k < b`; `neg(inr (inr k))` iff `ℓ < 0` and `k = 0` (spare 0 exists
  since `intBits ℓ ⩾ 1`).

The structure records the concrete data as it is, including rows of different lengths
(`cell`) and a declared n that differs from the row lengths (`inRange`). Such ill-formed
instances (no-instances of `Problem.IsYes`) are encoded as structures violating condition 7
or 8: if all `cell`s and `inRange`s were present, every row would have length `c ⩽ n` with
`c ⩾ min(n, size I)`, and a row's length is below `size I`, so `c = n`.

### Numbers

- **n (number of columns)** is written in unary, as the number of column elements: it is the
  dimension of the matrix, and the columns are the elements over which the set `T` ranges. It is
  capped at `size I`. The cap does not change n when the matrix has a row and is well formed
  (then n is the length of a row, which is less than `size I`). n is not also written in
  binary: well-formedness would then have to compare the number of column elements with a
  binary number, which a first-order sentence cannot do.
- **ℓ** is written in unary, as `#budget − #neg`, after being clamped to the range
  `[−1, n' + 1]`: a negative ℓ becomes −1 (every negative ℓ gives a no-instance), and an ℓ
  above n becomes `n' + 1` (every such ℓ gives a no-instance). When `n ⩽ size I` (always the
  case for a well-formed matrix with at least one row), this is the cap `min(ℓ, n + 1)`, by a
  bound polynomial in the size, together with the floor −1; it does not change the answer.
- **The one deviation from pure capping.** When `n > size I`, which happens only if the
  matrix has no row or is ill formed, both n and ℓ may be exponential in the size. With no row,
  the answer is exactly “0 ⩽ ℓ ⩽ n”, a comparison of two numbers given in binary, and capping
  each number separately by a bound polynomial in the size cannot preserve it: the instances
  (no row, n = 2ᵏ, ℓ = 2ᵏ) (a yes-instance) and (no row, n = 2ᵏ, ℓ = 2ᵏ + 1) (a no-instance)
  have sizes Θ(k), and for large k both numbers of both instances exceed any such bound, so
  the capped numbers coincide. The encoder therefore uses the comparison ℓ ⩽ n when it chooses
  `b`: `min(ℓ, n')` when 0 ⩽ ℓ ⩽ n, `n' + 1` when ℓ > n. With no row, the encoded structure
  then has the answer “0 ⩽ b ⩽ n'”, which is “0 ⩽ ℓ ⩽ n”. This is a comparison of two binary
  numbers, not a computation of the answer of p-BMCF in general.
- **Spare elements.** `Problem.size` counts the binary lengths `Nat.size n` and `intBits ℓ`,
  which may be much larger than the capped numbers; the spare elements (one per such bit, plus
  the `b` budget units) keep the universe large enough for the `le_card` bound. They carry no
  relation other than `budget` and `neg`.

### Size bounds

With `card = m + c + s`: `card ⩽ 3 · (size + 1)` (since `maxLen ⩽ Σ lengths`, `c ⩽ size`,
`b ⩽ n' + 1 ⩽ size + 1`), and `size ⩽ (card + 1)²` (since `Σ lengths ⩽ m · maxLen ⩽ m · c`,
and the binary lengths are counted among the spares).

### Faithfulness (`Spec.faithful`)

For every instance, `Problem.IsYes p I` iff the encoded structure is well formed and satisfies
`Spec.Holds p`. Proved in full: for well-formed instances, the encoded structure is well
formed, and `Holds` on it is `Problem.IsYes` of the instance with `c` columns, the same rows,
and the clamped ℓ, which has the same answer as `I`; for ill-formed instances, the encoded
structure is not well formed.

## The decoding (`Spec.decoding q`)

`Spec.decode` (computable) reads a presented structure on `Fin card`:

- the row elements and the column elements, each listed in increasing order
  (`decRowIdx`, `decColIdx`);
- `numCols` = the number of column elements;
- `rows` = for each row element, the list of its `one` entries along the column elements;
- `ell` = `#budget − #neg`.

It returns an instance for **every** presented structure (so `total` is immediate), and
soundness (`IsYes p (decode S) ↔ Holds p S`) holds for every structure, well formed or not:
the decoded matrix is always rectangular with `numCols` equal to its row length, and
`Holds` reads exactly the rows, columns, `one` entries and ℓ that the decoder reads. Elements
that are both rows and columns, and the relations `cell` and `inRange`, are read identically
by both sides or ignored by both; they are excluded by well-formedness anyway.

Run on small instances, the decoder recovers a well-formed instance exactly
(`(3, [[1,0,1],[0,0,1]], 2)`), turns `ℓ = −7` into `−1` and `ℓ = 5 > n = 2` into `3`, and
turns `(10⁶, [], 999999)` (size 41) into `(41, [], 41)`, a yes-instance like the original.

## Main statement

`MainStatement` is, verbatim, `∀ q, DescriptiveComplexity.NP.Complete (Spec.wellFormed q ⊓
Spec.problem q)`: for every p, p-BMCF restricted to well-formed structures is NP-complete in the
library's sense. It is stated, not proved and not assumed.
