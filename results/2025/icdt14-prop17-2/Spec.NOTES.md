# Notes on `Spec.lean`

`Spec.lean` states Proposition 17, case 2 (NP-hardness of deciding whether a
`(δ ≤ τ)`-repair exists, for the signature `(A₁, A₂)` and the inclusion constraint
`Γ_{A₁ ⊑ A₂}`) as

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is neither proved nor assumed. Everything else is proved in full and uses
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Declaration | Content |
|---|---|
| `Spec.L` | the vocabulary (declared with the library's `fo_language`) |
| `Spec.problem` | the problem on structures, `(view A).Holds` |
| `Spec.wfSentence`, `Spec.wellFormed` | the well-formedness sentence and `DecisionProblem.ofSentence wfSentence` |
| `Spec.encoding`, `Spec.encoding_size` | the encoding; its declared size is `Problem.size` (by `rfl`) |
| `Spec.faithful` | `encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)` |
| `Spec.decoding` | a computable `Decoding Spec.L wellFormed Problem.IsYes problem` |

## The vocabulary and the universe

The universe of the encoding of an instance `I` (`Spec.Univ I`) has three sorts:

* **index elements** `0, …, numIdx I − 1`. They are the points of the metric space, the row
  and column indices of the distance matrix, and the targets of the cell values.
  `numIdx I = max (capN I + 1) (max |dist| maxRowLen)`: enough for the capped points, for one
  more index used for out-of-range cell values (see below), and for every row and column
  index of the matrix as given.
* **cells**, one per position of the list `I.cells`.
* **bit positions** `0, …, Problem.size I − 1`, linearly ordered by `le`. Position `p` has
  place value `2^p`.

| Symbol | Arity | Meaning on the encoding of `I` |
|---|---|---|
| `idx`, `pos` | 1 | sort markers for index elements and bit positions |
| `le` | 2 | `p ≤ q` on bit positions (nothing else is related) |
| `point` | 1 | index `i` with `i < capN I` |
| `row` | 1 | index `i` with `i < I.dist.length` |
| `entry` | 2 | `(i, j)` with `i < I.dist.length` and `j < (I.dist[i]).length` |
| `neg` | 2 | the entry `(i, j)` is negative |
| `num`, `den` | 3 | bit `p` of `|numerator|` and of the denominator of the entry `(i, j)` |
| `tauNeg` | 0 | `τ < 0` |
| `tauNum`, `tauDen` | 1 | bit `p` of `|numerator|` and of the denominator of `τ` |
| `cell1`, `cell2` | 1 | the cell has attribute `A₁`, resp. `A₂` (these two also mark the cell sort) |
| `val` | 2 | the cell at list position `k` has the index element `min v_k (capN I)` as value |

The encoder `Spec.relBool` is a plain computable `def` with `Bool`-valued relations.

## How each number is written, and the capping

* **Number of points `n`: unary, capped.** The points are the index elements marked by
  `point`, so `n` is the size of a marked set. It is written in binary in an instance
  (`bits n` in `Problem.size`), so it is first capped:
  `capN I = min n (|dist| + 1)`. The bound `|dist| + 1` is at most the size of the instance.
  The answer does not change: if `n ≤ |dist| + 1` nothing changes; otherwise `n ≠ |dist|`, so
  the matrix is not `n × n` and the instance is a no-instance, and so is the capped one,
  since `|dist| + 1 ≠ |dist|`.
* **Cell values: the point itself, capped.** A cell value `v` is a point index (binary in
  the instance's size). The encoding links the cell to the index element `min v (capN I)` by
  `val`. A value `v < n` is the point `v` itself. A value `v ≥ n` (outside `M`, which makes
  the instance a no-instance, as `IsOver` fails) becomes `capN I`, an index element that is
  not a point, so the encoded database is still not over the points. The theorem
  `Spec.isYes_cap` proves that the capped instance `Spec.cap I` (both caps applied) has the
  same answer as `I`.
* **Distances and `τ`: binary, not capped.** The entries of the matrix and `τ` are rationals
  whose numerators and denominators can be exponential in the size of the instance, so the
  size bounds of `Encoding` (`card_le`) rule out writing them in unary. Capping them would
  change the answer, because the answer depends on the exact values (the triangle
  inequality, symmetry, and comparisons with `τ`). Each rational `q` is written as its sign
  (`neg`/`tauNeg`: `q.num < 0`), the binary digits of `|q.num|` (`num`/`tauNum`), and the
  binary digits of `q.den` (`den`/`tauDen`), on the bit positions. Every one of these
  numbers has fewer than `Problem.size I` bits (`ratSize q ≤ Problem.size I`), so
  `Problem.size I` positions are enough.
* **Number of bit positions.** There are exactly `Problem.size I` positions. This also gives
  the lower size bound `le_card` directly. The upper bound is
  `card ≤ 5 · (size + 1)`, since `numIdx I ≤ 3·size + 2` and the number of cells is at most
  the size.

## The distance matrix as given

`Problem.Instance` allows a matrix of any shape, so the encoding writes the matrix as
given rather than as a function on pairs of points: `row` marks the row indices and `entry`
marks the entries actually present. Entries that are absent have no sign or bits. On the
structure side, `Spec.View.Shape` ("the rows are exactly the points, and the entries are
exactly the pairs of points") holds on an encoded instance exactly when
`dist.length = capN I` and every row has length `capN I` (`Spec.Enc.shape_iff`). This is the
shape part of `IsFiniteMetric` for the capped instance.

## The problem on structures

`Spec.problem` holds of a structure `A` when `(view A).Holds`. `view A` reads off `A`:
the points (`point`), rows (`row`), entries (`entry`), cells with their attributes
(`cell1`/`cell2`) and values (`val`), the distance `distOf A x y` and the threshold `tauOf A`.
The rational numbers are read with the library's `binNum` along `le`. A zero denominator
reads as `0` (division in `ℚ`), but well-formedness excludes it. `View.Holds` is the
conjunction of:

1. `Shape`: the matrix is square over the points;
2. `Metric`: on the points, `δ ≥ 0`, `δ(x,y) = 0 ↔ x = y`, symmetry, triangle inequality
   (in the same quantifier order as `Instance.IsFiniteMetric`);
3. `0 < τ`;
4. `Over`: every value of a cell is a point;
5. `¬ Consistent val`: the database violates `Γ_{A₁ ⊑ A₂}`, i.e. some point is the value of
   an `A₁`-cell and of no `A₂`-cell (`InclusionConstraint` only asks whether the counts are
   zero or positive, so no counting is needed);
6. some map `E` sends every cell to a point at distance at most `τ` from its value, and the
   moved database satisfies `Γ_{A₁ ⊑ A₂}`.

These are exactly the conjuncts of `Problem.IsYes`. The input conditions (metric, `τ > 0`,
database over `M`, inconsistency) are part of `problem`, not of well-formedness, because
encoded instances that fail them must still be well formed (see below). Isomorphism
invariance is `Spec.View.holds_comap` together with the transport of the relations and of
`binNum` along isomorphisms.

## Well-formedness

`Spec.WF` (stated as the first-order sentence `Spec.wfSentence`, with
`Spec.realize_wfSentence : wfSentence.Realize A ↔ WF A`) says:

* the universe is partitioned into index elements, bit positions, `A₁`-cells and
  `A₂`-cells;
* `le` relates only bit positions and is a linear order on them;
* points and rows are index elements; an entry is a pair (row, index element); signs and
  bits of entries sit on entries, and bits sit on bit positions; the bits of `τ` sit on bit
  positions;
* every entry, and `τ`, has a nonzero denominator (some bit is set);
* `val` relates only cells to index elements, and every cell has exactly one value.

Every encoded instance is well formed (`Spec.Enc.wf`), whether it is a yes- or a
no-instance, malformed (non-square matrix, negative `τ`, values outside `M`) or not. So
`wellFormed` describes how instances are represented and says nothing about their answers.

Well-formed structures that are not encodings up to isomorphism do exist, and they are
harmless. Examples: non-reduced fractions, leading zero bits, more bit positions than
`Problem.size`, index elements that are neither points, rows, columns nor values. Lowest
terms (`gcd = 1`) are not first-order expressible and are not needed: such a structure
denotes the rational it spells, and the decoder reads exactly that rational.

## Faithfulness

`Spec.faithful` is proved by: well-formedness of encodings (`Enc.wf`); the capping lemma
(`isYes_cap`); exact readings of the binary numbers on encoded structures
(`Enc.distOf_idxPt`, `Enc.tauOf_eq`, through the library's `BinEnum`); the shape
correspondence (`Enc.shape_iff`); and a general lemma `Spec.transfer`. That lemma says a
`View` and an `Instance` are equidecided when the points and cells of the view are
enumerated injectively, in the order of the instance, with the same attributes, values
(out-of-range values pointing to non-points), distances and threshold, and the view is
square exactly when the instance's matrix is.

## The decoder

`Spec.Dec.dec`, a plain computable function on `FinPresentation Spec.L`:

* if the presented structure is not well formed (`WF` is decided on the finite tables),
  it returns `none`;
* if it is well formed but its matrix is not square over its points (`ShapeOK` fails), it
  returns the fixed no-instance `junk = ⟨0, [], [], 0⟩` (its `τ = 0` is not positive). The
  presented structure is then a no-instance of `problem` too;
* otherwise it returns `decodeI S`:
  * the points are listed in the order of the presentation (`pts`), and `numPoints` is their
    number;
  * the matrix is `δ(pts[i], pts[j])`, the rationals being read by the computable
    counterparts `rankB`/`numB`/`ratB` of `bitRank`/`binNum`/`ratOf`;
  * the cells are listed in the order of the presentation, each with its attribute and its
    value. The value is the position of the cell's value in `pts`, or `numPoints` when that
    value is not a point (an out-of-range value, as in the encoding);
  * `τ` is read in the same way as the distances.

Soundness (`Dec.dec_sound`) is again `transfer`, and totality on nonempty well-formed
presentations (`Dec.dec_total`) is immediate. On a small instance the decoder applied to the
(presented) encoding gives back the instance. An instance with a binary-huge `numPoints`
decodes to `junk`, as it should: it is a no-instance.

## Other choices

* **Index elements are shared.** A point, its row and its column are the same element, as
  in a well-formed instance, where row `i` and column `i` both refer to point `i`. This is
  what makes `Shape` first-order and lets distances be indexed by pairs of points directly.
* **No order on points or cells.** The answer does not depend on how points and cells are
  numbered, so only bit positions are ordered.
* **Two cell predicates instead of a cell sort plus a label.** `cell1`/`cell2` mark both
  "being a cell" and its attribute. Well-formedness makes them disjoint.
* **`τ` sign as a 0-ary relation.** `tauNeg` is a nullary relation symbol. The other
  rationals' signs are relations on their entry.
* **Rationals stay rationals.** The encoding does not rescale to a common denominator. Each
  rational keeps its own numerator and denominator, as in `Problem.Instance`, so the size
  accounting matches `ratSize` entry by entry.
