# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.7 of Arenas et al. (PODS 2024): the decision variant of
`DiversityExplicit[δ]` is NP-hard for some monotone, efficiently computable diversity
function δ that extends an ultrametric. The concrete problem is `Problem.IsYes q`
(see `Problem.NOTES.md`). The statement is

    def MainStatement : Prop :=
      ∃ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)

The constraints on δ (ultrametric `u`, diversity function, monotone, efficiently
computable) are all fields of `Problem.Param`, so `∃ q` ranges over exactly the
diversity functions the theorem allows.

## Vocabulary (`Spec.diversityInst`, `Spec.L q`)

The vocabulary is declared with the library's `fo_language` command. It has seven
relation symbols:

| symbol | arity | meaning |
|---|---|---|
| `item` | 1 | the element stands for an element of `S` |
| `posn` | 1 | the element is a bit position |
| `le` | 2 | linear order of the bit positions; it fixes the place values |
| `bit` | 2 | `bit a p`: the element `a` of `S` has bit 1 at position `p` |
| `num` | 1 | bits of the numerator `thNum` of the threshold |
| `den` | 1 | bits of the denominator `thDen` of the threshold |
| `mark` | 1 | the marked set of positions; its size is `k` (capped, see below) |

`Spec.L q` is this one vocabulary for every `q`. It is an `abbrev`, so the
`IsRelational` instance and the `DV…` predicates (from `fo_predicates`) apply to it
directly. The vocabulary does not depend on the fixed part, because δ and `u` are not
part of the input. They enter only through the semantics of `Spec.problem q`.

## Encoding (`Spec.encoding q`)

For an instance `i = (S, k, thNum, thDen)`, the universe is

    EncUniv i = {x // x ∈ i.S} ⊕ Fin (Problem.size i)

* **Items.** There is one element per element of `S` (the subtype of the `Finset`, so
  no sorting is needed). Item `a` has `bit a p` iff `a.testBit p`.
* **Positions.** There are `Problem.size i` bit positions, ordered by their index, so
  position `p` has place value `2^p`. Every number of the instance has bit length at
  most `Problem.size i`, so every number fits. The number of positions is the declared
  size itself, not the largest bit length. This keeps the bounds trivial and is only a
  polynomial (linear) amount of room.
* **Elements of `S`: binary.** A unary encoding is impossible here. The elements are
  arbitrary natural numbers (elements of the universe 𝒰) counted in binary by
  `Problem.size`, and the answer depends on their exact values through `u` and δ. No
  cap is possible either, because replacing an element by another value changes the
  distances.
* **Threshold `thNum / thDen`: binary.** Unary would break the size bound, since both
  numbers are counted in binary. A cap would change the answer: δ is an arbitrary
  function with values in `ℚ≥0`, and the encoder cannot know which thresholds are
  equivalent.
* **`k`: unary, capped.** The encoder writes `kCap i = min k (|S| + 1)` as the number
  of marked positions (the first `kCap i` positions). Unary `k` alone could break
  `card_le`, since `k` is counted in binary. The cap is at most `|S| + 1 ≤ size i`, so
  the marked set fits among the positions. The cap does not change the answer
  (`Spec.isYes_kCap`). If `k ≤ |S| + 1`, nothing changes. Otherwise no subset of `S`
  has `k` elements, and none has `|S| + 1` elements, so the instance is a no-instance
  both before and after capping. This includes the case `S = ∅`, where the cap is `1`
  and `1 < k` fails.
* **Size bounds.** `Nat.card (EncUniv i) = |S| + size i`, and `|S| + 1 ≤ size i`
  (`Spec.card_succ_le_size`). So `card ≤ 2 (size + 1)` and `size ≤ card + 1`: both
  bounds are linear. Because there are `size i` positions, `le_card` holds even though
  `k` is capped: the bit length of `k` is still paid for by positions.
* **`encoding_size`** holds by `rfl`: the encoding's `size` field is `Problem.size`.
* **Computability.** The relations are the plain `def` `Spec.encRel`, using `Bool`
  tests (`Sum.isLeft`, `Nat.testBit`, `decide` on `Fin` comparisons). The encoding
  does not depend on `q`.

## The problem on structures (`Spec.problem q`)

`Spec.problem q` reads an instance off *any* structure and asks the question of
`Problem.IsYes q` about it (`Spec.Holds`):

* `values A`: the set `S`, as the set of `valueOf a` over items `a`. Here `valueOf a`
  is the library's `binNum DVLe DVPosn (DVBit a)`, the sum of `2^rank` over the
  positions where `a` has a bit. The rank of a position is the number of positions
  strictly below it in `le`.
* `kOf A`: `k`, as the cardinality (`Set.ncard`) of the marked set.
* `numOf A`, `denOf A`: the threshold's numerator and denominator, as `binNum` of
  `num` and `den`.
* `Holds A q`: `1 < kOf A`, `denOf A ≠ 0`, and some `S' : Finset ℕ` with
  `↑S' ⊆ values A`, `S'.card = kOf A` and `numOf A / denOf A ≤ q.δ S'`. This is
  `Problem.IsYes q` word for word (`Spec.isYes_iff_holds`).

Since `binNum` and `bitRank` are defined for arbitrary relations, `Holds` makes sense on
every structure, including structures that are not well-formed. The problem is
isomorphism-invariant by the library's transport lemmas (`binNum_equiv`,
`ncard_setOf_equiv`, `relMap_equiv₁/₂`). The conditions `k > 1` and `thDen ≠ 0` stay
part of the question, as in `Problem.IsYes`, and are not well-formedness conditions.

## Well-formedness (`Spec.wfSentence q`, `Spec.wellFormed q`)

`wfSentence q` is a first-order sentence, written with the library's `fo%` syntax. Its
meaning, as a plain proposition, is `Spec.WF` (proved equivalent:
`Spec.realize_wfSentence`). It is the conjunction of:

1. every element is an item or a position, and not both;
2. `le` relates positions only;
3. `le` is reflexive on positions, transitive, antisymmetric, and total on positions,
   so it is a linear order of the positions;
4. `bit` relates an item to a position only;
5. `num`, `den` and `mark` hold of positions only;
6. distinct items differ in some bit, so they stand for distinct numbers and `|S|` is
   the number of items.

Every encoded structure satisfies it (`Spec.wf_encoding`). The sentence cannot
describe two properties of encodings, and neither affects the meaning of a structure:

* the number of positions (`size i` in an encoding) is a cardinality condition that
  is not first-order;
* the marked set is an initial segment of the positions in an encoding, but `k` is
  read as the size of the marked set, wherever it lies.

## Faithfulness (`Spec.faithful q`)

For every instance `i`, the encoded structure is well-formed. Also
`values = ↑i.S`, `kOf = kCap i`, `numOf = thNum` and `denOf = thDen`
(`values_encoding`, `kOf_encoding`, `numOf_encoding`, `denOf_encoding`, through the
library's `BinEnum` with the enumeration `posnPt` of the positions). So
`IsYes q i ↔ IsYes q {i with k := kCap i} ↔ (wellFormed q ⊓ problem q) (Univ i)`.

## Decoding (`Spec.decoding q`)

`Spec.decode` is a plain computation on a `FinPresentation`. Its output has:

* `S`: the image of `numB` (the bits of each item) over the elements marked `item`,
  as a `Finset`;
* `k`: the number of elements marked `mark`;
* `thNum`, `thDen`: `numB` of `num` and of `den`.

`numB` is a `Finset` sum of `2 ^ rankB`, where `rankB` counts the positions below a
position. They are proved equal to the library's `binNum` and `bitRank` (`numB_eq`,
`rankB_eq`). The library's own versions of these equalities are private to its files,
so they are re-proved here.

Because `Spec.problem q` is defined from the read-off instance, the decoded instance is
equidecided with every presented structure, well-formed or not (`decode_sound`). So the
decoder always returns `some`, and `total` holds trivially. On a well-formed structure
the decoded instance is the one the structure describes: `|S|` is the number of items,
and every decoded number is below `2^(number of positions)`.

## Summary of choices

* One vocabulary for all `q`. δ and `u` appear only in the semantics.
* Elements of `S` and the threshold are in binary over a shared, ordered block of
  `size i` positions.
* `k` is in unary, as the size of a marked set of positions, after capping it at
  `|S| + 1`, which preserves the answer.
* The problem is defined on all structures by reading the instance off them, so junk
  structures have a well-defined meaning. The well-formedness sentence still requires
  the shape of an encoding: sorts, a linear order of the positions, typed relations,
  and distinct items.
