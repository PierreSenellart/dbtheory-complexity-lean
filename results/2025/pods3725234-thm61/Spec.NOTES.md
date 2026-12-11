# Notes on Spec.lean

Spec.lean states Theorem 6.1 of the paper ("for every odd integer k ≥ 1,
k-Counterfactual Explanation(ℝ, D₁) is NP-complete even when |S⁺| = |S⁻| =
(k + 1)/2") with the DescriptiveComplexity library, for the concrete problem
`Problem.IsYes q` of Problem.lean. `MainStatement` is stated and not proved;
everything else is proved, with no `sorry` and no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.

## Declarations

| Lean | Role |
|---|---|
| `Spec.cfLang`, `Spec.L q` | the vocabulary (`L q` is `cfLang` for every `q`) |
| `Spec.CFHolds k A` | the yes-instances, read off a structure |
| `Spec.problem q` | `CFHolds q.val` as a `DecisionProblem` (with its isomorphism invariance) |
| `Spec.coreSentence`, `Spec.shapeSentence` | the two halves of well-formedness |
| `Spec.wfSentence q`, `Spec.wellFormed q` | well-formedness (`coreSentence ⊓ shapeSentence`, not depending on `q`) |
| `Spec.CoreWF`, `Spec.ShapeWF` | the meaning of the two sentences (`realize_coreSentence`, `realize_shapeSentence`) |
| `Spec.enc`, `Spec.encoding q` | the encoding of `Problem.Instance` (`encoding q` is `enc` for every `q`) |
| `Spec.encoding_size q` | its declared size is `Problem.size` |
| `Spec.faithful q` | `IsYes q i ↔ (wellFormed q ⊓ problem q) (encoding of i)` |
| `Spec.decode`, `Spec.decoding q` | the computable decoder and the bundled `Decoding` |
| `MainStatement` | `∀ q, NP.Complete (wellFormed q ⊓ problem q)` |

## The vocabulary

| Symbol | Arity | Meaning |
|---|---|---|
| `pos` | 1 | a point of `S⁺` |
| `neg` | 1 | a point of `S⁻` |
| `query` | 1 | the point `x̄` |
| `coord` | 1 | a coordinate (a dimension index) |
| `bitpos` | 1 | a bit position |
| `le` | 2 | linear order of the bit positions; the `m`-th position from the bottom has place value `2^m` |
| `entry p c` | 2 | the vector of the point `p` has an entry at coordinate `c` |
| `sgn p c` | 2 | the entry of `p` at `c` is negative |
| `numBit p c b` | 3 | bit `b` of the absolute value of the numerator of the entry of `p` at `c` |
| `denBit p c b` | 3 | bit `b` of the denominator of the entry of `p` at `c` |
| `ellSgn` | 0 | `ℓ` is negative |
| `ellNum b` | 1 | bit `b` of the absolute value of the numerator of `ℓ` |
| `ellDen b` | 1 | bit `b` of the denominator of `ℓ` |

A number written by a set of bit positions is decoded by the library's
`binNum` (`natVal` in Spec.lean): the sum of `2^rank` over the set, where the
rank of a position is the number of positions strictly below it in `le`. A
rational is `(−1 if the sign holds, else 1) · num / den` (`ratVal`), computed
in `ℚ`; `entryVal p c` is the entry of `p` at `c` and `ellVal A` is `ℓ`.

## The encoding (`Spec.enc`)

For an instance `i` with lists `S⁺` (length `a`), `S⁻` (length `b`), `x̄` and
`ℓ`, the universe is the disjoint union

* `a + b + 1` points: one per position of the list `S⁺`, one per position of
  the list `S⁻`, and one for `x̄`;
* `D` coordinates, where `D = dimBound i` is the largest length of a vector in
  the instance (`x̄` and every vector of `S⁺` and `S⁻`);
* `size i` bit positions (`Problem.size`, the declared bit size), ordered by
  their index, position `m` carrying place value `2^m`.

The relations: `pos`, `neg`, `query`, `coord`, `bitpos` mark the five sorts;
`le` is the order of the bit positions (and relates nothing else);
`entry p c` holds iff `c` is less than the length of the vector of `p`; for
such an entry `r` (a Lean `ℚ`, hence in lowest terms with a positive
denominator), `sgn p c` holds iff `r < 0`, `numBit p c m` iff bit `m` of
`|num r|` is 1, and `denBit p c m` iff bit `m` of `den r` is 1; no `sgn`,
`numBit` or `denBit` fact is written at a missing entry. `ℓ` is written the
same way by `ellSgn`, `ellNum`, `ellDen`.

### Choice of representation of numbers

* **Counts are unary.** The dimension `n` is the number of coordinate
  elements, and `|S⁺|`, `|S⁻|` are numbers of point elements. These are the
  only natural numbers of the instance (the parameter `k` is fixed, not part of
  the instance).
* **Rationals are binary.** The coordinates of the vectors and `ℓ` are
  arbitrary rationals whose bit length is what `Problem.size` counts. Written
  in unary (even after clearing denominators) they would need a universe
  exponential in the size, which the `card_le` bound of `Encoding` forbids. No
  cap applies: the answer depends on the exact values of the coordinates and
  of `ℓ` (a capped value changes distances and hence the classification), and
  capping a rational would not make it a natural number anyway. So no number is
  capped.
* **Sign–magnitude with numerator and denominator.** Every entry and `ℓ` are
  written as sign, `|numerator|` and denominator, the encoder using the reduced
  form stored by Lean's `ℚ`. Structures may carry unreduced fractions; they
  denote the same rational, which is all the semantics reads.
* **Number of bit positions.** There are `size i` positions, which is enough
  for every numerator and denominator (each has bit length at most the
  `ratSize` of its rational, itself at most `size i`). The universe then has
  `a + b + 1 + D + size i` elements, so `Nat.card ≤ 5 · (size + 1)` (since
  `a, b, D ≤ size`) and `size ≤ Nat.card`: both bounds of `Encoding` are
  linear.

### Ill-formed instances

Problem.lean makes every input that violates `WellFormed` a no-instance; the
encoding represents every input faithfully, including ill-formed ones:

* vectors of different lengths are represented through `entry` (the
  coordinates are `0, …, D−1` with `D` the largest length, and a shorter
  vector simply has no entry at the last coordinates); such encodings violate
  well-formedness;
* repeated vectors in the list `S⁺` (or `S⁻`) are distinct point elements with
  equal vectors; the problem then rejects them (see below);
* a vector in both `S⁺` and `S⁻` gives two point elements (one `pos`, one
  `neg`) with equal vectors. This is allowed, as in Problem.lean, which does
  not require `S⁺` and `S⁻` to be disjoint;
* a negative or zero `ℓ` is represented by `ellSgn` and the bits of `ℓ`.

## Well-formedness (`wfSentence`)

`wfSentence q = coreSentence ⊓ shapeSentence`, a first-order sentence of
`cfLang` (the same for every `q`).

`coreSentence` (meaning `CoreWF`):
1. there is exactly one `query` element;
2. there is at least one coordinate (`n > 0`);
3. every point (`pos`, `neg` or `query`) has an `entry` at every coordinate
   (all vectors have the same length `n`).

`shapeSentence` (meaning `ShapeWF`):
1. every element has exactly one of the five sorts;
2. `le` holds only between bit positions and is a linear order on them
   (reflexive on bit positions, transitive, antisymmetric, total on bit
   positions);
3. `entry` holds only from a point to a coordinate; `sgn` only at entries;
   `numBit`, `denBit` only at entries and bit positions; `ellNum`, `ellDen`
   only at bit positions;
4. every denominator is nonzero: every entry has some `denBit`, and some
   `ellDen` holds.

Every encoded instance satisfies `shapeSentence` (`shapeWF_enc`), and it
satisfies `coreSentence` exactly when all its vectors have the same positive
length (`coreWF_enc_iff`). So among the conditions of `Problem.WellFormed`,
"`n > 0`" and "every vector has dimension `n`" are enforced by the
well-formedness sentence; the others are part of the problem.

## The problem (`CFHolds k A`)

On a structure `A`, the real vector space is `Coords A → ℝ`, indexed by the
coordinate elements; the vector of a point `p` is `vecOf p`, its entries cast
to `ℝ`; `posSet A` (resp. `negSet A`) is the set of the vectors of the `pos`
(resp. `neg`) points. `CFHolds k A` is the conjunction of

* `Nat.card {pos points} = (k + 1)/2` and `Nat.card {neg points} = (k + 1)/2`
  (the restriction of Theorem 6.1, the list lengths of Problem.lean);
* distinct `pos` points carry distinct vectors, and so do distinct `neg`
  points (the `Nodup` conditions on the lists);
* `k ≤ (posSet A ∪ negSet A).ncard` (the standing assumption `|S⁺ ∪ S⁻| ≥ k`);
* `0 < ellVal A` (`ℓ > 0`);
* for some `query` point `x`, some `y : Coords A → ℝ` has `dist1 (vecOf x) y ≤ ℓ`
  and is classified differently from `vecOf x` by `knnPos k (posSet A) (negSet A)`.

`dist1` is the ℓ₁ distance `∑ᶠ i, |u i − v i|` and `knnPos` is word for word
`Problem.knnPositive` over an arbitrary index type (`knnPositive_iff`,
`l1Dist_eq_dist1` identify them on `Fin n`). The count and the ℓ > 0
conditions are first-order for a fixed `k` but are kept in the problem, next to
the conditions that compare rational values (distinctness of vectors,
`|S⁺ ∪ S⁻| ≥ k`), which compare products of numbers (`a/b = c/d` iff
`a·d = b·c`) rather than bits. The well-formedness sentence only describes the
shape of a representation.

`CFHolds` is isomorphism-invariant (`cfHolds_iso`): an isomorphism maps points,
coordinates and bit positions to points, coordinates and bit positions,
preserves every decoded number, and reindexes the vector space by the induced
bijection of coordinates, which preserves ℓ₁ distances and the classifier.

`isYes_readInstance_iff` relates `CFHolds` to `Problem.IsYes`: along lists
without repetitions of the coordinates (at least one), of the `pos` points and
of the `neg` points, and the unique `query` point, the concrete instance read
off the structure (`readInstance`) is a yes-instance exactly when the structure
satisfies `CFHolds`. Both `faithful` and the decoder use it.

## Faithfulness (`faithful`)

`faithful q i : IsYes q i ↔ (wellFormed q ⊓ problem q) (enc.Univ i)`. If all
vectors of `i` have the same positive length, the encoding is well formed and
the instance read off it along its points and coordinates in index order is
`i` itself (`readInstance_enc`), the encoded numbers decoding to the entries and
`ℓ` (`entryVal_enc`, `ellVal_enc`). Otherwise the encoding is not well formed
and `i` is not a yes-instance (`uniform_of_isYes`).

## The decoder (`decode`, `decoding`)

`decode S` checks the core of well-formedness by a `Bool` computation
(`coreB`, equivalent to `CoreWF`); if it fails, it returns `none`. Otherwise it
lists the coordinates, the `pos` points and the `neg` points of the
presentation in increasing order of their index in `Fin S.card`, takes the
first `query` point as `x̄`, reads every entry and `ℓ` with `entryB`/`ellB`
(the rank of a bit position is the number of bit positions below it, the number
the sum of `2^rank` over its bits, computed as `Finset` sums), and returns the
instance whose `S⁺`, `S⁻` are the lists of the vectors of the `pos`, `neg`
points and whose `x̄` and `ℓ` are those read. The decoder does not need the
shape conditions; it is total on all well-formed presentations
(`decode_total`) and sound on every presentation it decodes (`decode_sound`).

## Computability

`encRel` (the encoder's relations) and `decode` are plain computable
definitions, and the check script compiles both. The encoder and the decoder
were also run on small instances: a well-formed instance with
`S⁺ = [[1/2, −3]]`, `S⁻ = [[2, 0], [7, −1/5]]`, `x̄ = [0, 0]`, `ℓ = 5/3`
decodes back to itself, and instances with vectors of different lengths decode
to `none`.

## Parameter

`q : Problem.Param` is the odd integer `k`. The vocabulary, the
well-formedness sentence and the encoding do not depend on it; the problem
uses `q.val` for the counts `(k + 1)/2`, the bound `k ≤ |S⁺ ∪ S⁻|` and the
classifier `f^k`.
