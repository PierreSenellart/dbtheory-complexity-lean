# Notes on `Spec.lean`

`Spec.lean` restates the problem of `Problem.lean` on finite structures. That problem is
Proposition 17, case 1, of the published paper: a single attribute and a uniform coincidence
constraint. The file states its NP-hardness as

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

It provides:

- the vocabulary `Spec.L`;
- the problem `Spec.problem`;
- the well-formedness sentence `Spec.wfSentence` and `Spec.wellFormed`;
- the encoding `Spec.encoding`, with `Spec.encoding_size : encoding.size = Problem.size`;
- the faithfulness proof `Spec.faithful`;
- the decoding `Spec.decoding`.

`MainStatement` is neither proved nor assumed. Everything else is proved, using only the
standard axioms.

## The vocabulary `Spec.L`

| symbol | arity | meaning |
|---|---|---|
| `pt x` | 1 | `x` is a point of `M` |
| `entry x y` | 2 | the distance matrix has an entry in row `x`, column `y` |
| `cell c` | 1 | `c` is a cell of `D` |
| `val c p` | 2 | `D(c) = p` |
| `pos k` | 1 | `k` is a bit position |
| `le k k'` | 2 | the order of the bit positions |
| `dneg x y` | 2 | `δ(x, y) < 0` |
| `dnum x y k` | 3 | bit `k` of the absolute value of the numerator of `δ(x, y)` |
| `dden x y k` | 3 | bit `k` of the denominator of `δ(x, y)` |
| `tneg` | 0 | `τ < 0` |
| `tnum k`, `tden k` | 1 | bits of the numerator (absolute value) and denominator of `τ` |
| `gam g` | 1 | `g` stands for a member of `Γ` |
| `gunit g u` | 2 | `u` is a unit of `g`; the member of `Γ` that `g` stands for is its number of units |

The vocabulary is declared with the library's `fo_language`. The predicates reading it
(`Spec.Pt`, `Spec.Val`, …) are written by hand. The library's `fo_predicates` cannot write
the one for the nullary symbol `tneg`.

## How each part of an instance is represented

### Distances and the threshold: in binary

The entries of the matrix and `τ` are rationals. `Problem.size` counts the binary length of
each one's numerator and denominator. A unary encoding (a marked set per number) would need a
universe exponential in the size, which `card_le` forbids. Capping does not help either, since
a rational cannot be replaced by a polynomially bounded natural number. So these numbers are
written in binary, which is the library's representation for numbers that must be exponential
(`DescriptiveComplexity.Numbers.BinRel`). The bits sit on the bit positions, and `le` orders
the positions. A number's value is `DescriptiveComplexity.binNum`, the sum of `2 ^ rank` over
its 1-bits, where the rank of a position is the number of positions strictly below it.

A rational `q` is stored as three things: its sign (`q < 0`), `|num q|`, and `den q`. The
structure-level value is `Spec.ratVal neg a b`, which is `a / b` or `-(a / b)`, following
Lean's convention `a / 0 = 0`. The encoder only ever writes a positive denominator. A
structure whose denominator bits are all zero reads as the rational 0, and the decoder reads
it the same way. Zero is stored with sign "not negative".

The encoding of an instance `I` has exactly `Problem.size I` bit positions, ordered by their
index, so the rank of position `k` is `k`. This choice:

- leaves room for every numerator and denominator, because each fits in `natBits ≤ ratBits ≤
  size I` bits (`Spec.num_lt`, `Spec.ratBits_δ_le_size`); unused high positions are leading
  zeros;
- makes the no-compression bound `le_card` immediate, as in the library's
  `binarySubsetSumEncoding`. That includes junk instances, whose out-of-range cell values or
  overlong rows add to `Problem.size`.

The order `le` is a relation symbol, so the structure has to say that it is linear. This is
the first part of the well-formedness sentence.

### The coincidence constraint: capped, then unary

`Γ` is a finite set of natural numbers. Its members count in binary in the size, so they
cannot be written in unary as they are. The encoder first caps each member `g` to
`min g (numCells + 1)`; the bound `numCells + 1 ≤ size I` is polynomial in the size. The
capped value is then written in unary: one element marked `gam` per member of `Γ`, and that
many units related to it by `gunit`. The structure's constraint (`Spec.gammaA`) is the set of
unit counts of the `gam` elements.

The cap does not change the answer. `Γ` is only ever queried at a profile, the number of cells
at a point, and a profile is at most `numCells`. For `m ≤ numCells`, `min g (numCells + 1) = m`
exactly when `g = m` (`Spec.Enc.gammaA_enc`). So `Γ` and the capped set agree on every number
that can occur. Members that cap to the same value keep distinct `gam` elements, so the
universe still has one element per member of `Γ`.

### Points and cells: elements, not numbers

Points and cells are universe elements. The value of a cell is a `val` edge to a point
element, not a number. The encoding's point elements are the indices `0, …, numIdx - 1`, where
`numIdx = max (number of rows) (length of the longest row)`; on a square matrix this is
`|M|`. The cells are `0, …, numCells - 1`, and cell `j` is `val`-related to the point
`cells[j]` when that index is below `numIdx`. Point names are irrelevant, as
`Problem.NOTES.md` already observes, so no order on points or cells is part of the vocabulary.

### Malformed instances

`Problem.IsYes` makes an instance a no-instance when its matrix is not square or its database
is not over `M`. Such instances are still encoded within the size bounds.

- **Non-square matrix.** Using `numIdx` points covers rows that are too long as well as rows
  that are missing. `entry x y` marks the entries that exist, and absent entries carry no bits:
  `Problem.Instance.δ` reads them as `0`. `entry` is total on the points exactly when the
  matrix is square (`Spec.Enc.sq_ov_of_wf`).
- **Cell value out of range.** A value `≥ numIdx` gives the cell no `val` edge. A value in
  `[|M|, numIdx)` only occurs when the matrix is not square.

Both requirements, "`entry` is total on the points" and "every cell has exactly one value,
which is a point", are part of the well-formedness sentence. The encoding of a malformed
instance is therefore not well-formed, so it is a no-instance of `wellFormed ⊓ problem`, as
faithfulness requires.

### Size and cardinality

`encoding.size` is `Problem.size` itself (`encoding_size` is `rfl`). The universe has
`numIdx + numCells + size + |Γ| + Σ_{g∈Γ} min g (numCells + 1)` elements. Each of `numIdx`,
`numCells` and `|Γ|` is at most `size`, because every row, entry, cell and member of `Γ`
counts at least one in `size`. Hence:

- `card_le`: the universe has at most `5 · (size + 1)²` elements;
- `le_card`: `size ≤ card`.

## The well-formedness sentence

`Spec.wfSentence`, whose meaning is `Spec.WF` (`Spec.wellFormed_iff`), has three parts:

1. `le` is a linear order on the elements marked `pos`: reflexive, antisymmetric, transitive
   and total there;
2. `entry x y` holds for all points `x`, `y`: the matrix is square;
3. every cell has exactly one `val`-successor among the points.

Nothing else is required. Elements may carry several sorts, or none, and relations may hold
outside their intended sorts. Elements marked `gam` and units may be anything. The problem's
semantics reads each relation only on its intended arguments (bits only at positions, values
only at points, units through `gunit` from `gam` elements), so such extra facts are ignored.
The decoder ignores them too. The requirements kept are the ones the decoder needs (parts 2
and 3) and the one that makes the binary numbers meaningful (part 1). The decoder itself does not depend on
part 1, since it computes `binNum` by the same formula as the semantics, whatever `le` is.

## The problem `Spec.problem`

`Spec.Holds A` mirrors `Problem.IsYes`, except for the two conditions moved into
well-formedness, squareness and "`D` is over `M`":

- `A` is finite;
- the distance `Spec.distA` is a metric on the points: non-negative, zero exactly on equal
  points, symmetric, and satisfying the triangle inequality;
- `0 < τ`;
- the database is inconsistent: some point's number of cells `{c | cell c ∧ val c v}` is not
  in `Γ`;
- some map `E` sends every cell to a point, so that each point receives a number of cells in
  `Γ`, and `δ(d, E c) ≤ τ` whenever `val c d` holds for a point `d`.

Isomorphism invariance is `Spec.holds_iso`. It uses the library's transport lemmas for
`binNum` and for `Set.ncard`.

## Faithfulness and the decoding

Both are derived from one statement, `Spec.Match.holds_iff`. A `Spec.Match I A` gives
bijections between the points of `A` and `Fin |M|`, and between the cells of `A` and
`Fin numCells`. Under them, `A` carries `I`'s distances, threshold and cell values, and `A`'s
constraint agrees with `Γ` on every number up to `numCells`; `I` is square and its database is
over `M`. Given a match, `Holds A ↔ Problem.IsYes I`.

- **Faithfulness** (`Spec.faithful`). If `I` is square and over `M`, its encoding is
  well-formed and matches `I` (`Spec.Enc.wf_enc`, `Spec.Enc.matchEnc`). Conversely, a
  well-formed encoding forces both conditions (`Spec.Enc.sq_ov_of_wf`). Otherwise `IsYes I`
  is false and the encoding is not well-formed.
- **Decoding** (`Spec.decoding`). `Spec.Dec.decode` reads an instance from a presented
  structure:
  - the points, in increasing order of their `Fin` index, are `0, …, |M| - 1`, and the
    matrix is read through `Spec.Dec.distD`;
  - the cells, in increasing order, form the list of values; a cell's value is the index of
    the first point it is `val`-related to;
  - `Γ` is the set of unit counts, read exactly, with no cap;
  - `τ` is read like the distances.

  It returns `none` unless the presentation passes parts 2 and 3 of the well-formedness
  sentence (`Spec.Dec.Checks`, a decidable proposition over `Fin card`). Under those checks
  the presented structure matches the decoded instance (`Spec.Dec.matchDec`), which gives
  soundness. Well-formed presentations pass the checks, which gives totality.

## Computability

`Spec.relBool`, the encoder, and `Spec.Dec.decode`, the decoder, are plain computable
definitions; `scripts/CheckSpec.lean` compiles both. During development they were run with
`#eval` on small instances; those checks are not part of the repository:

- an encoded instance, presented as tables and decoded, gives back the instance, except that
  members of `Γ` above `numCells + 1` come back capped;
- a non-square instance with an out-of-range cell decodes to `none`.
