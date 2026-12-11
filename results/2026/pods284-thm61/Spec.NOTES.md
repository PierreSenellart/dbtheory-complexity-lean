# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.1, item 2, of Standke and Kimelfeld ("Tractability Frontiers of
the Shapley Value for Aggregate Conjunctive Queries") over the problem family of
`Problem.lean`. For each value `q : Problem.Param` of the fixed part (a schema `S`, a case
`Q`, a localized and efficiently computable `τ`), it gives a vocabulary `L q`, an encoding of
instances `(Dⁿ, Dˣ, f)` as finite `L q`-structures, the counting problem `problem q`, a
well-formedness sentence `wfSentence q`, a proof of faithfulness, and a computable decoder.
`MainStatement` is the dictated statement. It is stated and not proved.

**See `REPORT.md`.** `MainStatement` is false for the cases whose query is Boolean. The
encoding has nothing to do with this: on those cases `Problem.count` is identically `0`.

## The number that is computed

The number is `Problem.count`, fixed by `Problem.lean`: `Shapley(f, Dup ∘ τ ∘ Q)[D] · |Dⁿ|!`
on a valid input, and `0` otherwise. The transformation to and from the Shapley value is
given in `Problem.NOTES.md`.

## The vocabulary `L q`

All symbols are unary or binary. The vocabulary depends on `q` only through the number of
relation names of the schema, `|S|`, and the largest arity `maxArity q = max S`
(`S.foldr max 0`).

| Symbol | Arity | Meaning on an encoded instance |
|---|---|---|
| `const` | 1 | the element is a constant |
| `pos` | 1 | the element is a bit position |
| `endo` | 1 | the element is a fact of `Dⁿ` |
| `exo` | 1 | the element is a fact of `Dˣ` |
| `target` | 1 | the element is the fact `f` |
| `neg` | 1 | the element is a negative constant |
| `name i`, for `i < |S|` | 1 | the element is a fact of relation `i` |
| `less` | 2 | strict order of the positions |
| `bit` | 2 | `bit(c, p)`: bit `p` of `|c|` is `1` |
| `arg j`, for `j < maxArity q` | 2 | `arg j (g, c)`: the constant at position `j` of fact `g` is `c` |

`L q` is `⟨fun _ => Empty, Rel q⟩`, so it is relational.

## The encoding (`encoding q`)

The universe of instance `I` is `Univ q I`, the disjoint union of:

1. `{z // z ∈ consts I}`: the constants of the active domain of `Dⁿ ∪ Dˣ` (`consts`, using
   `Problem.adom`).
2. `Fin (width I)`: the bit positions. `width I` is the largest binary length
   `Nat.size |z|` of a constant (`0` if there is no constant).
3. `{g // g ∈ facts I}`: the facts of `Dⁿ ∪ Dˣ`.
4. `Fin (pad q I)`: padding. `pad q I` is `0` when `Problem.Valid q I` holds, and
   `Problem.size I` otherwise.

The relations are computed by `relB`: they read off the element and test it against `I`.
They use `decide` on finite sets, `Int.natAbs`, `Nat.testBit`, and `List.getElem?`. Padding
elements are in no relation.

### Choices

* **Constants as elements.** Each distinct constant is one element, so two occurrences of
  the same constant are the same element. Joins in `Q` therefore become equality of
  elements, which is first order.
* **Constants in binary.** A constant is an arbitrary integer, and its size in
  `Problem.size` is its binary length plus one. A unary encoding (a marked set of `|z|`
  elements) would make the universe exponential in the size, which breaks `card_le`.
  Capping is not available either: `τ` is an arbitrary efficiently computable function of
  the exact values, so replacing a constant by a smaller one can change `τ`, and with it
  the duplicates in the bag and the count. So every constant is written in binary:
  * a sign predicate `neg`;
  * the bits of `|z|` through `bit`, over one shared set of `width I` positions that are
    linearly ordered by `less`.

  Sharing the positions makes "two constants have the same value" first order: same sign,
  and the same bits at every position.
* **No other number is written in unary.** Relation names are bounded by the fixed schema,
  so they are symbols (`name i`). Argument positions are bounded by the fixed maximal arity,
  so they are symbols too (`arg j`). There is no other number in the input.
* **Facts as elements.** A fact is an element. Its relation name is a unary mark, and
  binary relations `arg j` link it to its arguments. The alternative is one relation of
  arity `S[i]` per schema relation, with copies for `Dⁿ`, `Dˣ` and `f`. Facts as elements
  were chosen for three reasons:
  * the vocabulary stays of arity at most 2;
  * nullary facts need no special case;
  * `f` is a single marked element (`target`).

  A fact that is in both `Dⁿ` and `Dˣ` cannot be represented in this format. Such an input
  is not valid, though (see the next item).
* **Inputs that are not valid.** `Problem.count` is `0` on an input that violates
  `Problem.Valid`, in any of these ways:
  * a fact is not over the schema (its relation name is outside `S`, or it has the wrong
    arity);
  * `Dⁿ ∩ Dˣ ≠ ∅`;
  * `f ∉ Dⁿ`.

  Such inputs cannot be represented in the fixed vocabulary in general: relation names are
  arbitrary, and so are arities. The encoder therefore adds `Problem.size I` padding
  elements without any sort. The well-formedness sentence rejects the result, so the
  restricted problem returns `0` there, which is `Problem.count` (`not_realize_wfSentence`).
  Checking `Valid` is a polynomial-time test, since the schema is fixed.
* **Size bounds** (`encoding.card_le`, `encoding.le_card`), with `|Univ| = |consts| +
  width + |facts| + pad`:
  * `|Univ| ≤ 4 · (size + 1)`. Each of the four parts is at most `Problem.size I`.
  * `size ≤ 2K · (|Univ| + 1)²`, with `K = |S| + 1 + maxArity q`. On a valid input, every
    fact has size at most `K · (width + 1)`. On an invalid input, `size = pad ≤ |Univ|`.

  `encoding_size` holds by `rfl`: the declared size is `Problem.size`.

## The counting problem (`problem q`)

A finite structure is read back as an instance by `decode`, from its Boolean relation table:

* `rank p` is the number of `q'` with `less(q', p)`;
* the value of a constant `c` is `(neg c ? −1 : 1) · Σ_{bit(c,p)} 2^{rank p}`;
* the relation name of a fact element is `Σ_{name i (g)} i`;
* its arguments are `argD j g = Σ_{arg j (g,c)} value(c)`, for `j < S.getD rel 0`;
* `Dⁿ` and `Dˣ` are the images of the `endo` and `exo` elements;
* `f` is read the same way from the sums over the `target` elements.

On a well-formed structure, every one of these sums has exactly one nonzero term, so each
reads a unique object.

`problem q` returns `Problem.count q (decode A)` on every finite structure, well formed or
not, and `0` on infinite ones. Isomorphism invariance is `decode_equiv`: the decoded
instance is invariant under any bijection that preserves the table. The problem is
"`Problem.count` of the instance that the structure presents". Its definition contains no
Shapley-specific logic.

## The well-formedness sentence (`wfSentence q`)

It is the conjunction of eleven first-order sentences, written with the library's `fo%`
syntax:

| Conjunct | Content |
|---|---|
| `wfSorts` | every element has exactly one of the sorts `const`, `pos`, `endo`, `exo` |
| `wfOrder` | `less` is a strict linear order on the positions, and only relates positions |
| `wfBits` | `bit` relates a constant to a position; a `neg` element is a constant with some bit `1` (no negative zero) |
| `wfValues` | two constants with the same sign and the same bits are equal |
| `wfWidth` | every position is at most some position that carries a bit `1` (no unused top positions) |
| `wfNames` | the fact elements are exactly the elements with a `name`, and each has exactly one |
| `wfArgDom` | `arg j (x, y)` only holds when `y` is a constant and `x` has a name of arity greater than `j` |
| `wfArgFun` | a fact of relation `i` has exactly one constant at each position `j < S[i]` |
| `wfFacts` | two fact elements with the same name and the same arguments are equal |
| `wfConsts` | every constant is an argument of some fact |
| `wfTarget` | exactly one element is `target`, and it is `endo` |

`wellFormed q` is `DecisionProblem.ofSentence (wfSentence q)`.

Every encoding of a valid instance satisfies the sentence (`realize_wfSentence`, one lemma
per conjunct). The sentence was written to be tight: every well-formed finite structure
should be isomorphic to the encoding of the valid instance it decodes to. This converse
direction is **not** proved in Lean. Nothing in the required declarations depends on it,
because the decoder is sound on every structure.

## Faithfulness (`faithful q`)

The goal is `Problem.count q I = (problem q).restrict (wfSentence q) (Univ I)`:

* **valid `I`:** the encoding satisfies `wfSentence`, and `decode` of the encoder's table
  is `I` (`decode_relB`).
* **invalid `I`:** the padding falsifies `wfSorts`, so both sides are `0`.

## The decoder (`decoding q`)

`dec S = some (decode S.relBool)` for every presentation `S`. It never returns `none`, so
`total` holds trivially. `sound` holds because `problem q (Fin S.card)` is, by definition,
the count of the decoded instance (`problem_eq`). The decoder is computable: it uses finite
sums over `Fin S.card`, `Finset.filter`/`image` on `Fact` (which has decidable equality),
and `List.ofFn`.

## Other remarks

* The decoder takes polynomially many steps in the size of the presentation. It does
  arithmetic on numbers of at most `|universe|` bits, and the decoded instance has size
  polynomial in the structure. `scripts/check.sh` enforces computability only; this
  running-time remark is not checked.
* `MainStatement` is placed at top level, exactly as dictated. It uses the library's
  `DescriptiveComplexity.SharpP.OneCallHard`, that is, `#P`-hardness under one-call
  (metric-style) first-order reductions.
