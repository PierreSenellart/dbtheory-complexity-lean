# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.1 of the paper ("The DiversityComputation[δ_W] problem of
the Weitzman diversity function δ_W is NP-hard"), in its decision variant, for the
concrete problem of `Problem.lean`:

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is stated but neither proved nor assumed. Everything else (faithfulness
of the encoding, its size bounds, the decoding) is proved without `sorry`, and uses only
the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

## Vocabulary `Spec.L`

It is declared with the library's `fo_language`. All symbols are relations.

| symbol  | arity | meaning on an encoded instance |
|---------|-------|--------------------------------|
| `pt`    | 1 | `a` is an element of `S` |
| `pos`   | 1 | `p` is a bit position |
| `le`    | 2 | a linear order: the elements of `S` in index order, then the bit positions in index order |
| `num`   | 3 | `num(a, b, p)`: the numerator of `d(a, b)` has bit 1 at position `p` |
| `den`   | 3 | `den(a, b, p)`: the denominator of `d(a, b)` has bit 1 at position `p` |
| `thNum` | 1 | `thNum(p)`: `|thNum|` has bit 1 at position `p` |
| `thDen` | 1 | `thDen(p)`: `thDen` has bit 1 at position `p` |
| `neg`   | 0 | the numerator `thNum` of the threshold is negative |

Readers of the symbols are `Spec.WDPt`, `Spec.WDPos`, …, `Spec.WDNeg`. They are written
by hand: `fo_predicates` cannot elaborate a reader for a nullary symbol.

## Encoding (`Spec.encoding`)

For an instance `i` with `n = i.card` (the length of the table):

- **Universe**: `Fin n ⊕ Fin (Problem.size i)`. There is one element per element of `S`
  and one bit position per unit of the declared size. The declared size is exactly
  `Problem.size` (`encoding_size` is `rfl`).
- **Size bounds**: the universe has `n + size ≤ 2 · size` elements (since
  `n ≤ size`). Conversely, `size ≤` the number of elements. Both bounds are linear.
- **Numbers in binary**: every numerator and denominator of the distance table, and the
  threshold, is written in binary over the bit positions. Bit `p` of a number is at the
  bit position of index `p` (`Nat.testBit`). The place value `2^p` is carried by the
  order `le`: the decoding is the library's `binNum le pos`. Every number `x` of the
  instance has `Nat.size x ≤ Problem.size i`, so it fits in the bit positions. The default
  entry `(0, 1)` also fits, since `Problem.size i ≥ 2`.
- **Why not unary**: the instructions favor unary numbers (the size of a marked set)
  wherever the size bounds allow. They do not allow it here. `Problem.size` counts
  numerators, denominators and the threshold by their binary length, so a unary encoding
  would make the universe exponential in the declared size. That violates `card_le`.
  Capping is not possible either. The answer `δ_W(S) ≥ th` depends on the exact rational
  values of the distances and of the threshold. Replacing any of these numbers by its
  minimum with a polynomial bound changes the answer in general. For example, with
  `n = 2` and `d(0,1) = 2^k`, we have `δ_W(S) = 2^k`, so the instance is a yes-instance
  iff `th ≤ 2^k`, while its size is `O(k)`. Capping the distance below `2^k` turns
  `th = 2^k` into a no-instance. Capping the threshold below `2^k` turns `th = 2^k + 1`
  into a yes-instance. So no number is written in unary. The only quantity
  that is naturally unary is `n = |S|`, the number of `pt` elements.
- **Sign of the threshold**: `thNum ∈ ℤ` is written as its absolute value in binary
  (`thNum`), plus the nullary relation `neg`, which holds iff `thNum < 0`. The threshold
  denominator `thDen ∈ ℕ` is written in binary (`thDen`). Denominators equal to zero
  (of distances or of the threshold) are encoded as they are, by the empty set of bits.
  They make the instance a no-instance through `Problem.IsYes`.
- **Order**: `le` is a linear order on the whole universe. The elements of `S` come first,
  in index order, followed by the bit positions, in index order. On the positions, the
  order gives the place values. On the elements of `S`, it fixes which element is element
  `0, 1, …` of the table. This is what makes the structure determine the instance, and
  not only the instance up to a permutation of `S`. This follows the library's binary
  encoding of subset-sum instances (`BinarySubsetSum`), whose order also covers the
  items as well as the bit positions.
- **Ill-shaped tables**: `Problem.Instance` allows any list of lists, so some tables are
  not `n × n`. For such an instance (`squareB i = false`), the encoder leaves the `n`
  elements of `S` unmarked: `pt` is empty, so these elements are neither `pt` nor `pos`.
  The well-formedness sentence rejects such structures, and these instances are
  no-instances of `Problem.IsYes` (which requires a square table). The encoder decides
  only this syntactic condition. It never computes the answer. For square tables, the
  structure determines the instance exactly. Distance entries are read through
  `Problem.Instance.entry`, as the problem itself reads them.
- **Computability**: `relBool` is a plain `def` built from `Nat.testBit`, `decide` on
  `Fin` comparisons, and `List.all`. It is compiled by `scripts/CheckSpec.lean`, and it
  was tested by evaluating `decode` on presentations of encoded instances (round trips
  `decode (encode i) = some i` on square instances).

## The problem on structures (`Spec.problem`)

`Holds A` holds when some `e : Fin n → A` satisfies two conditions:

- `e` enumerates the `pt` elements in increasing `le` order. This is the library's
  `BinEnum le pt e`: `e` is injective, its range is exactly the `pt` elements, and
  `le (e j) (e j') ↔ j ≤ j'`.
- The instance `readInstance e` is a yes-instance of `Problem.IsYes`. Its table is
  `n × n`, and entry `(r, c)` is `(binNum (num (e r) (e c)), binNum (den (e r) (e c)))`.
  Its threshold numerator is `±binNum thNum`, with sign `neg`, and its threshold
  denominator is `binNum thDen`.

So the semantics on structures *is* `Problem.IsYes`. There is no second formalization of
the Weitzman diversity or of the metric axioms that could drift from the concrete one.

There is at most one such enumeration (`binEnum_unique`, through the library's
`BinEnum.bitRank_eq`), so `Holds A ↔ Problem.IsYes (readInstance e)` for any increasing
enumeration `e` (`holds_iff`). Isomorphism invariance holds because an isomorphism
carries enumerations to enumerations, and because `binNum` transports along
isomorphisms (`binNum_equiv`).

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence, written with the library's `fo%` syntax. Its
meaning is `Spec.WF` (`realize_wfSentence`):

1. every element is `pt` or `pos`, and not both;
2. `le` is a linear order (reflexive, transitive, antisymmetric, total);
3. every `pt` element is `le`-below every `pos` element;
4. `num(a, b, p)` and `den(a, b, p)` hold only for `pt` elements `a`, `b` and a `pos`
   element `p`;
5. `thNum(p)` and `thDen(p)` hold only for `pos` elements `p`.

Every encoded instance with a square table satisfies it (`Enc.wf_of_square`). Encoded
ill-shaped instances violate clause 1 (`Enc.not_wf_of_not_square`).

The sentence leaves some conditions to `problem` (through `Problem.IsYes`), because they
are part of the question and not of the shape of the input: that `S` is nonempty, that
the denominators are positive, the metric axioms, and the threshold comparison. An
encoding with `n = 0` (table `[]`) is well formed and a no-instance, as in
`Problem.lean`. The sentence cannot express that the number of positions equals the size
of the instance, and it does not need to.

## Faithfulness (`Spec.faithful`)

For every instance `i`, `Problem.IsYes i ↔ (wellFormed ⊓ problem) (encoding.Univ i)`.

- **Square table**: the encoding is well formed. `Sum.inl` is the increasing enumeration
  of `S`, and `readInstance` along it gives back `i` exactly (`Enc.readInstance_ptE`):
  same table, same `thNum` and same `thDen`, not just equal rationals.
- **Ill-shaped table**: both sides are false.

## Decoding (`Spec.decoding`)

`Spec.decode : FinPresentation L → Option Problem.Instance` is computable:

- It checks that the presented `le` is a linear order (`Dec.isLinOrdB`). If it is not,
  it returns `none`.
- It lists the `pt` elements and sorts them by `le` (`List.mergeSort`).
- It reads every number as `∑ 2 ^ rank` over its bits. The rank of a position is the
  number of positions strictly `le`-below it (`Dec.numB`, `Dec.rankB`).
- It builds the table along the sorted list, and the threshold with the sign `neg`.

`decode` is sound: on a linear order, the sorted list is an increasing enumeration, and
`Dec.numB` equals `binNum`, so the decoded instance is `readInstance` along that
enumeration. It is total on well-formed nonempty presentations, since clause 2 of
`wfSentence` is the linearity that `decode` checks. Structures that fail the other
clauses but have a linear `le` are also decoded. This is harmless: soundness holds for
every decoded presentation.
