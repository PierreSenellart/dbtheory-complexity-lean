# Notes on Spec.lean

`Spec.lean` states Corollary 4.7(2), second sentence, of "Query Repairs" (ten Cate, Kolaitis,
Lutz): ⪯^cod-generalization-verification is DP-complete for a bounded number of input
examples. The concrete problems are those of `Problem.lean` (one per bound `b : Problem.Param`).
`MainStatement` reads: for every bound `b`, `wellFormed b ⊓ problem b` is in DP, and for some
bound `b` it is DP-hard.

## Declarations

| Declaration | Content |
|---|---|
| `Spec.Rel`, `Spec.L q` | The relational vocabulary (the same for every `q`). Maximum arity 4. |
| `Spec.tbl x` | The relation table of the encoding of `x`, indexed by natural numbers. |
| `Spec.encoding q` | Universe `Fin (size x + 1)`; a tuple is in a relation iff the tuple of its indices is in `tbl x`. |
| `Spec.encoding_size` | `(encoding q).size = Problem.size` (by `rfl`). |
| `Spec.decodeT M T` | Decodes a table `T` on `M` positions into a `Problem.Instance`. |
| `Spec.readInst q A` | The instance read from a structure `A`: its rank-indexed table, decoded by `decodeT`. |
| `Spec.problem q` | `A` is finite and `readInst q A` satisfies `Problem.IsYes q`. |
| `Spec.wfSentence q`, `Spec.wellFormed q` | The first-order well-formedness sentence, and the problem it defines. |
| `Spec.faithful q` | Encodings are well formed and are read back as the instance they encode. |
| `Spec.presRank`, `Spec.presInv`, `Spec.presTab`, `Spec.ranksDistinct` | The ranks of the elements of a presented structure, the first element of a given rank, the rank-indexed table read by direct lookup, and the test that ranks are pairwise distinct. |
| `Spec.decode`, `Spec.decoding q` | The computable decoder and the bundled `Decoding`. |

## The encoding

**Universe.** An instance `x` is encoded over the positions `0, 1, …, M - 1`, with
`M = Problem.size x + 1`. The universe is `Fin M`, with a binary relation `lt` that is the
strict order `<` of positions. Every piece of the instance is attached to positions.
`Problem.size x` bounds every index the encoding needs: bit positions of numbers, list lengths,
the number of examples, and the number of facts of each example. So `M = size + 1` always
suffices. The positions not used by `x` are padding.

The size bounds of `Encoding` hold linearly: `card = size + 1`, in both directions. Fixing `M`
as `size + 1`, instead of the largest index actually used, keeps the bounds trivial. It costs
at most a linear number of padding positions.

**Numbers in binary.** The relation names, values and variables are natural numbers, and
`Problem.size` counts their binary length. A number `n` attached to a tuple of positions `t`
is written as the set of positions `j` with `(t, j)` in a "bit" relation, meaning bit `j` of
`n` is `1`. Since `n < 2 ^ M`, all its bits fit.

These numbers cannot be written in unary, as the size of a marked set. A value `2^k` has size
about `k`, so a unary encoding would break the no-padding bound `card_le`. Capping is also
excluded: these numbers are identifiers. Replacing them by their minimum with a polynomial
bound would merge distinct relation names, values or variables, and change the answer.
Replacing them by small identifiers (renaming) is ruled out by the no-compression bound
`le_card`: `Problem.size` counts the bits of the original numbers.

**Lengths in unary.** Every length is written in unary, as a downward-closed marked set of
positions `{0, …, ℓ - 1}`:

* the length of the head (`headLen`);
* the number of body atoms (`bodyLen`);
* the arity of each atom (`atomArity`) and of each fact (`factArity`);
* the length of each example tuple (`tupLen`);
* the number of examples on each side (`ex`);
* the number of facts of each example (`fact`).

All these lengths are at most `Problem.size x`. No other numbers occur in an instance. The
bound `b` is the fixed part (`Problem.Param`) and is not encoded.

**Lists** (the head, the body, the argument lists, the tuples) keep their order and their
repetitions. The `i`-th entry is attached to position `i`. The body is a list of atoms in
`Problem.lean`, and its order and repetitions are encoded faithfully, although they do not
matter semantically.

**Finite sets** (`E⁺`, `E⁻`, and the database of each example) have no order, so they are
listed in a canonical computable order and the `i`-th element is attached to position `i`:

* facts are sorted by the lexicographic order of `factKey f = name :: args`;
* examples are sorted by the lexicographic order of `exKey (I, a) = a :: (sorted fact keys of I)`.

Both keys are injective with a computable left inverse (`unFactKey`, `unExKey`).

**Two copies.** The relations about queries take a Boolean `s` (`true`: `q`, `false`: `q'`).
The relations about examples take a Boolean `p` (`true`: `E⁺`, `false`: `E⁻`).

**Relations** (all arguments are positions):

| Symbol | Arity | Meaning |
|---|---|---|
| `lt` | 2 | `x < y` |
| `headLen s` | 1 | `i < ` length of the head of query `s` |
| `headBit s` | 2 | bit `j` of the `i`-th answer variable is 1 |
| `bodyLen s` | 1 | `i < ` number of body atoms |
| `atomName s` | 2 | bit `j` of the relation name of atom `i` is 1 |
| `atomArity s` | 2 | `k < ` number of arguments of atom `i` |
| `atomArg s` | 3 | bit `j` of argument `k` of atom `i` is 1 |
| `ex p` | 1 | `e < ` number of examples of side `p` |
| `fact p` | 2 | `f < ` number of facts of example `e` |
| `factName p` | 3 | bit `j` of the relation name of fact `f` of example `e` is 1 |
| `factArity p` | 3 | `k < ` arity of fact `f` of example `e` |
| `factArg p` | 4 | bit `j` of argument `k` of fact `f` of example `e` is 1 |
| `tupLen p` | 2 | `k < ` length of the tuple of example `e` |
| `tupBit p` | 3 | bit `j` of entry `k` of the tuple of example `e` is 1 |

The encoder (`tbl`, `encoding`) is a plain computable definition. The `#guard`s at the end of
`Spec.lean` evaluate it on a small instance, and check that decoding its encoding gives the
instance back.

## The problem on structures

A structure is read through the ranks of its elements: the rank of `a` is the number of
elements `b` with `lt(b, a)`. The rank-indexed table (`readTab`) says which tuples of ranks
occur in which relation. It is decoded by `decodeT`, the same function the computable decoder
uses:

* a number is the sum of `2^j` over its set bits `j < M`;
* a list consists of the entries at the marked indices, in increasing order;
* a finite set is the image of the marked indices.

`problem q` holds on `A` when `A` is finite and the decoded instance satisfies
`Problem.IsYes q`. That predicate includes `Problem.WellFormed` and the bound
`numExamples ≤ q`.

The reading only depends on the structure up to isomorphism, so `problem q` is a
`DecisionProblem`. It is defined on every structure, junk included. Restricted to the
well-formed structures it is the concrete problem, through the representation described
below.

## Well-formedness (`wfSentence`)

`wfSentence q` is a first-order sentence, the conjunction of:

1. **`lt` is a strict linear order.** On a finite structure, the ranks are then a bijection
   onto `0, …, M - 1`.
2. **Unary lengths are prefixes.** Each length relation is downward closed in its last
   argument: `headLen`, `bodyLen`, `atomArity` for both queries, and `ex`, `fact`,
   `factArity`, `tupLen` for both sides.
3. **No data outside existing entries.**
   * A bit or argument is only attached to an existing entry:
     `headBit → headLen`, `atomName → bodyLen`, `atomArity → bodyLen`,
     `atomArg → atomArity`, `factName → fact`, `factArity → fact`,
     `factArg → factArity`, `tupBit → tupLen`.
   * A fact or tuple entry only belongs to an existing example: `fact → ex`, `tupLen → ex`.
4. **Distinct facts.** Within each example, two fact positions never describe the same fact,
   with the same name bits, arity and argument bits (`distinctFacts`).
5. **Distinct examples.** On each side, two example positions never describe the same
   example, with the same set of facts (each matched by an equal fact) and the same tuple
   (`distinctExamples`).

The well-formed structures are, up to isomorphism, the encodings of instances, with two
freedoms:

* any number of positions, as long as all lengths, indices and bits fit (the encoder uses
  exactly `size + 1`);
* any order of the examples of each side and of the facts of each example (the encoder
  sorts them).

In a well-formed structure, example positions correspond one-to-one to the examples of the
instance read, and fact positions to its facts. So the number of examples is the number of
`ex` positions.

The sentence does not include the conditions of `Problem.WellFormed` (safety, arities, tuples
from the active domain), nor the bound on the number of examples. Like in `Problem.lean`, these
are part of the yes-instance predicate: ill-formed inputs are no-instances, not junk.

## Faithfulness and decoding

* `faithful q` is proved in full. Encodings satisfy `wfSentence q` (`enc_wf`), and reading the
  encoding of `x` gives back exactly `x` (`readInst_enc`, from the round-trip lemma
  `decodeT_tbl`).
* `decoding q` is built on the computable `decode`, in three steps:
  1. It computes the rank of every element once (`presRank`, stored in an array).
  2. It checks that distinct elements have distinct ranks (`ranksDistinct`): every element
     is the first element of its rank, as found by `presInv`, a linear search through
     `Fin S.card`. If the check fails, `decode` returns `none`.
  3. Otherwise it decodes the rank-indexed table `presTab` with `decodeT`. `presTab` is
     defined separately for each arity of the vocabulary, `1` to `4`, and is `false` for any
     other arity, which has no relation symbol. A tuple of ranks `(r₀, …, r_{k-1})` is in
     relation `R` when each `rᵢ` is the rank of some element `aᵢ` (`presInv`) and
     `R(a₀, …, a_{k-1})` holds in the presentation. Each lookup is a direct search, not an
     enumeration of tuples.

  Soundness: when the check succeeds, ranks are injective, so the element of a given rank is
  unique. The table `presTab` is then exactly the rank-indexed table `readTab` of
  `Fin S.card` (`presTab_iff`, `readInst_pres`). When the check fails, `decode` returns no
  instance, and soundness holds vacuously. Totality: on a well-formed structure, `lt` is a
  strict linear order, so an element has a strictly smaller rank than every element above it.
  Ranks are therefore injective (`presRank_inj`) and the check succeeds
  (`ranksDistinct_of_inj`).

## Other choices

* The vocabulary `L q` does not depend on `q`. The bound only enters through `Problem.IsYes q`.
* `problem q` requires `Finite A`, because the reading uses cardinalities. Complexity classes
  only look at finite structures anyway.
* `wfSentence` and `wellFormed` are `noncomputable` (first-order sentences built by the `fo%`
  macro). `problem`, the encoder and the decoder are computable.

## Changes from the previous statement

The previous statement was rejected by the lint of the decoder. Its rank-indexed table
searched, for every tuple of ranks, all tuples of elements with these ranks (`anyTuple`), a
recursion over the arity that used its result under a function. The decoder was changed as
follows:

* `anyTuple` is removed.
* The element of a given rank is found by a linear search (`presInv`).
* `presTab` is written arity by arity (`1` to `4`), so that every tuple it builds has a fixed
  length.
* `decode` first checks that ranks are pairwise distinct, which holds on every well-formed
  structure, and returns `none` otherwise. The previous `decode` returned an instance on every
  presented structure. `Decoding` only requires an instance on well-formed nonempty ones.

The following are unchanged: the vocabulary, the encoder, the problem on structures
(`problem`, `readInst`, `readTab`, `decodeT`), the well-formedness sentence, and the proof of
faithfulness. No recursion remains in the encoder or the decoder, so neither `Coding.Budget`
nor any `Spec.Bound` certificate is used.
