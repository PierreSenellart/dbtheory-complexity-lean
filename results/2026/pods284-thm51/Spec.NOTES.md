# Notes on `Spec.lean`

Statement of Theorem 5.1, item 2 of Standke & Kimelfeld (PODS 2025) with the
`DescriptiveComplexity` library, for the counting problems `Problem.count q` of
`Problem.lean` (the natural-number code `ratCode` of `Shapley(f, α ∘ τ ∘ Q)[D]`, and `0` on
illegal inputs; the code and its polynomial-time inverse are described in
`Problem.NOTES.md`).

## Declarations

| Lean | Role |
|---|---|
| `Language.shapleyDb`, `Spec.L q` | the vocabulary (the same for every `q`), relational |
| `Spec.decodeTable T` | the instance that a relation table `T` describes (computable) |
| `Spec.decodeStr A` | the same for a structure `A` (read off its relations if `A` is finite) |
| `Spec.problem q` | the count of `A` is `Problem.count q (decodeStr A)` |
| `Spec.wfSentence q`, `Spec.wellFormed q` | the well-formedness sentence, and the decision problem it defines |
| `Spec.encoding q`, `Spec.encoding_size` | the encoding of instances, with `size = Problem.size` |
| `Spec.faithful q` | `Problem.count q I = (problem q).restrict (wfSentence q) (encoding of I)` |
| `Spec.pRank`, `Spec.pBits`, `Spec.pRelName`, `Spec.pArity`, `Spec.pArgPart`, `Spec.pArgVal`, `Spec.pFactOf`, `Spec.pFactsOf`, `Spec.pTargetName`, `Spec.pTargetArity`, `Spec.pTargetArg`, `Spec.pTargetFact`, `Spec.decodePres S` | the instance that a presented structure `S` describes, read on `Fin S.card` (computable); `decodePres_eq : decodePres S = decodeTable S.relBool` |
| `Spec.Bound.pTargetArity_le` | the size certificate `pTargetArity S ≤ S.card * S.card` |
| `Spec.decoding q` | the decoder `S ↦ some (decodePres S)`, with its soundness |
| `MainStatement` | the claim, exactly as dictated |

## The vocabulary

The universe of a structure has two kinds of elements.

* **Fact elements**, of three sorts, given by unary relations: `endo(e)` (a fact of the
  endogenous part `Dⁿ`), `exo(e)` (a fact of the exogenous part `Dˣ`), and `target(e)` (the
  fact `f` whose Shapley value is asked for).
* **Positions**, `pos(p)`, strictly linearly ordered by `lt(p, p')`. The *rank* of a position
  is the number of positions before it, so the positions are `0, 1, …, N − 1`. Positions
  serve both as argument indices and as digit indices.

A fact `R(a₀, …, a_{k−1})`, where `R` is a natural number and the `aᵢ` are integers, is
described on its element `e` by four relations.

* `relMark(e, p)`: `rank(p) < R`. The relation name is written **in unary**, as the number
  of positions marked for `e`. Names are capped first (see below).
* `hasArg(e, i)`: `rank(i) < k`. The arity is written **in unary**, as the number of
  positions marked for `e`, and `i` stands for the argument index `rank(i)`.
* `argNeg(e, i)`: `a_{rank(i)} < 0`.
* `argBit(e, i, p)`: the binary digit of rank `rank(p)` of `|a_{rank(i)}|` is `1`, i.e.,
  `Nat.testBit |a_{rank(i)}| (rank p)`. The arguments are written **in binary**, as a sign
  and the digits of the absolute value.

### Why each number is written the way it is

* **Arguments (constants) are in binary.** `Problem.size` counts each constant by its bit
  length. A unary encoding would make the universe exponential in the size of the instance,
  which `Encoding.card_le` forbids. A constant cannot be capped either: the value function `τ`
  is an arbitrary efficiently computable function of the tuples of constants, and the query
  compares constants for equality (joins) and with the constants of `Q`, so any change of a
  value can change the answer.
* **Arities are in unary.** The arity of a fact is at most its size.
* **Relation names are capped, then written in unary.** A name `R` can be exponential in its
  bit length, so unary is not possible as is. The encoder replaces every name `R` by
  `min(R, nameBound q)`, where `nameBound q = 1 + max {name of a relation of the schema S}`
  (`capFact`, `capInst`). This bound depends only on the fixed part, so it is polynomial
  (constant) in the size of the instance, and capping does not change the answer
  (`count_capInst`).
  - If the instance is legal (`Problem.Valid`), every fact of `Dⁿ ∪ Dˣ` has a name of the
    schema, hence below the bound, and `f ∈ Dⁿ`. Capping then changes nothing.
  - If the capped instance is legal, then every capped name is a name of the schema, hence
    below the bound, so the original names were already below it, and capping changed nothing.
    This uses the fact that every name `≥ nameBound q` is outside the schema.
  So `Problem.count q (capInst q I) = Problem.count q I`. In particular, an illegal instance
  stays illegal, and its count stays `0`.

## The problem on structures

`problem q` returns, on a structure `A`, `Problem.count q` of the instance that `A`
describes. That instance is computed by `decodeTable` from the relation table of `A`:

* `rank(p)` is the number of `p'` with `lt(p', p)`;
* the relation name of `e` is the number of `p` with `relMark(e, p)`;
* the arity `k` of `e` is the number of `i` with `hasArg(e, i)`;
* the argument at index `j < k` is `±∑ {2^rank(p) | argBit(e, i, p)}` for the `i` with
  `hasArg(e, i)` and `rank(i) = j` (a sum over all such `i`), negative iff `argNeg(e, i)`;
* `Dⁿ` (resp. `Dˣ`) is the set of the facts of the `endo` (resp. `exo`) elements;
* `f` is read off the `target` elements: its name, arity, and arguments are the sums of those
  of the `target` elements. On a well-formed structure, there is exactly one.

On an infinite structure, the count is that of an empty instance. Only finite structures are
ever read. Invariance under isomorphism (`decodeStr_iso`) holds because `decodeTable` only
uses sums over the universe and images of sets of elements, which a bijection that preserves
the relations leaves unchanged (`decodeTable_equiv`).

The semantics is **not restricted** to well-formed structures: on a structure that is not
well-formed, `problem q` is still the count of the instance read off it. The claim is stated
for `(problem q).restrict (wfSentence q)`, which is `0` off the well-formed structures.

## Well-formedness

`wfSentence q` is a first-order sentence, the conjunction of:

1. `wfSorts`: every element has exactly one of the sorts `endo`, `exo`, `target`, `pos`;
2. `wfTarget`: there is exactly one `target` element;
3. `wfOrder`: `lt` relates positions only, and is irreflexive, transitive, and total on the
   positions;
4. `wfRelMark`: `relMark(e, p)` only for a fact element `e` and a position `p`, and the
   positions marked for `e` form an initial segment (`relMark(e, p) ∧ lt(p', p) → relMark(e, p')`);
5. `wfHasArg`: the same for `hasArg`;
6. `wfArgNeg`: `argNeg(e, i)` only for an argument index (`hasArg(e, i)`) whose absolute value
   is nonzero (some `argBit(e, i, p)`), so that `0` has a single representation;
7. `wfArgBit`: `argBit(e, i, p)` only for an argument index and a position;
8. `wfDistinct`: two distinct `endo` elements (or two distinct `exo` elements) differ in one of
   `relMark`, `hasArg`, `argNeg`, `argBit`. Since 4–7 make the representation of a fact
   unique, this says that they describe distinct facts, matching the `Finset`s `Dⁿ` and `Dˣ`.
   An `endo` element and an `exo` element may describe the same fact. The instance is then
   illegal and its count is `0`, but it is an instance, and the encoding produces such
   structures. The `target` element may describe the same fact as an `endo` element, which is
   the legal case `f ∈ Dⁿ`.

Every encoded instance satisfies the sentence (`enc_wf`). Two freedoms remain on well-formed
structures, and both are harmless:

* **The number of positions** is not fixed. Any number of positions large enough to hold the
  marks and digits describes the same instance.
* **Relation names above `nameBound q`** are allowed. They describe instances whose relation
  names are outside the schema, which are illegal, with count `0`. The encoder never produces
  them, because it caps names, but they are still instances.

## The encoding

`encoding q` maps an instance `I` to the structure on

    Univ q I = {g ∈ capped Dⁿ} ⊕ {g ∈ capped Dˣ} ⊕ Unit ⊕ Fin (Problem.size I + nameBound q)

where the capped `Dⁿ` and `Dˣ` are the images of `Dⁿ` and `Dˣ` under `capFact q`, the `Unit`
element is the target fact `capFact q f`, and the positions are `0, …, Problem.size I + nameBound q − 1`
with their natural order. The relations are computed by `encRel q I` (a plain computable
`def`, using `Nat.testBit`, comparisons, and `List.getD`).

* **Number of positions.** `Problem.size I` positions are enough for the arity and for the
  digits of every argument, since both are bounded by the size of the fact (`fact_bounds`).
  `nameBound q` more are enough for every capped name. With this choice, `Encoding.le_card`
  is immediate (`size ≤ card`), and `Encoding.card_le` holds with
  `card ≤ (nameBound q + 4)(size + 1)`, since every fact has size at least 1.
* **Size.** `(encoding q).size = Problem.size` (`encoding_size`, by `rfl`).
* **Faithfulness** (`faithful`). Every encoded instance is well-formed (`enc_wf`). Reading it
  back gives `capInst q I` (`decodeTable_enc`), whose count is that of `I` (`count_capInst`).

## The decoding

`decoding q` has decoder `dec S = some (decodePres S)`, a computable function of the
presented structure `S`, defined on every presented structure. `decodePres` reads the
relation table `S.relBool` on the universe `Fin S.card`:

* `pRank S p`: the number of elements `p'` with `lt(p', p)` (the cardinality of a filter of
  the universe);
* `pRelName S e`, `pArity S e`: the number of `p` with `relMark(e, p)`, the number of `i` with
  `hasArg(e, i)`;
* `pBits S e i`: the sum of `2 ^ pRank S p` over the `p` with `argBit(e, i, p)`;
* `pArgPart S neg e k`: the sum of `pBits S e i` over the `i` with `hasArg(e, i)`,
  `pRank S i = k`, and `argNeg(e, i) = neg`; the argument at index `k` is
  `pArgVal S e k = pArgPart S false e k − pArgPart S true e k`, an integer obtained from two
  natural numbers;
* `pFactOf S e`: the name `pRelName S e` and the arguments `pArgVal S e k` for
  `k < pArity S e`; `pFactsOf S s`: the facts of the elements of the sort `s`;
* the target fact `pTargetFact S`: the sum of the names of the `target` elements, and, for `k`
  below the sum `pTargetArity S` of their arities, the sum of their non-negative parts at `k`
  minus the sum of their negative parts at `k` (on a well-formed structure there is exactly one
  `target` element, and these are its name and arguments).

These are the quantities of `decodeTable`, rearranged: `decodePres_eq` proves
`decodePres S = decodeTable S.relBool` on **every** presented structure (a count of the
elements satisfying a test is a sum of `1`s, and a sum of signed absolute values is the
difference of the sums of the non-negative and of the negative ones). Hence there is still no
junk case: soundness (`Problem.count q (dec S) = problem q (Fin S.card)`) holds on every
presentation, well-formed or not, and totality is immediate.

### Size bounds for the linter

Every number that bounds an iteration or is an exponent in the decoder is a count in the sense
of the linter (`scripts/CodingLint.lean`):

* ranks, relation names, and arities are cardinalities (`Finset.card`) of filters of the
  universe, so `2 ^ pRank S p` is a fixed base to a count (a number with at most `S.card`
  binary digits), and `List.range (pArity S e)` is a range bounded by a count;
* the bound `pTargetArity S` of the arguments of the target fact is a sum, which is given the
  size certificate `Spec.Bound.pTargetArity_le : ∀ S, pTargetArity S ≤ S.card * S.card`, with
  no hypothesis (each arity is at most `S.card`).

There is no recursion in the decoder, so `Coding.Budget` is not used.

## Changes from the previous statement

The previous statement (`previous/`) was rejected by the lint of the decoder
(`previous/REPORT.md`): its decoder was `decodeTable S.relBool`, a function generic in the type
of the universe and in the relation table, in which ranks, names, and arities were sums
(`Finset.sum` of `1`s), not counts. So `2 ^ rank p` was flagged as a power, `List.range
(arity e)` made the fact element `e` (and the type of the universe, its `Fintype` instance, and
the table) be required as fixed, and the arguments were sums of integers
(`Int.instAddCommMonoid`, not known to the linter).

What changed:

* **The decoder** is now `decodePres`, written on the presented structure `S` itself, with
  cardinalities in place of sums of `1`s and with each integer argument computed as a
  difference of two sums of natural numbers. The size certificate
  `Spec.Bound.pTargetArity_le` is added. `decodePres_eq` proves that it computes exactly the
  instance that `decodeTable` computed, on every presented structure.
* **Nothing else.** The vocabulary `Language.shapleyDb`, the problem on structures
  `problem q` (still defined through `decodeStr` and `decodeTable`), the well-formedness
  sentence `wfSentence q`, the encoding, and the proofs `encoding_size` and `faithful` are
  those of the previous statement, unchanged. `Spec.lean` now also imports
  `DescriptiveComplexity.Decoding` (for `FinPresentation`, already available through
  `Counting.Encoding`).

## Imports

`Spec.lean` imports `Problem`, and from the library `Counting.Encoding` (`CountFaithful`,
`CountDecoding`), `Counting.Restrict` (`CountingProblem.restrict`), `Counting.Reduction`
(`SharpP.OneCallHard`), `Decoding` (`FinPresentation`), `Syntax` (the `fo%` notation for the sentences), and `Vocabulary`
(`fo_language`).
