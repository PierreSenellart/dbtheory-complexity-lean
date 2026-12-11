# Notes on `Spec.lean`

`Spec.lean` restates the family of counting problems of `Problem.lean` (Corollary 7.2 of
Standke and Kimelfeld) over finite relational structures, using the DescriptiveComplexity
library. For every value `q : Problem.Param` of the fixed part (the schema and the aggregate
query `A = α ∘ τ^i_id ∘ Q`), it defines:

- `Spec.L q`: the vocabulary;
- `Spec.problem q`: the counting problem;
- `Spec.wfSentence q` and `Spec.wellFormed q`: well-formedness;
- `Spec.encoding q`, `Spec.encoding_size q`, `Spec.faithful q`: the encoding of instances,
  its size, and its faithfulness;
- `Spec.decoding q`: the decoder.

`MainStatement` is stated at top level and is neither proved nor assumed.

## The number computed

`Problem.count` already returns a natural number: `encodeRat (Shapley(f, A)[D])` on valid
instances, and `0` on invalid ones. `encodeRat v = Nat.pair (encodeInt p) q` for `v = p/q`
in lowest terms. `Problem.NOTES.md` gives the polynomial-time maps in both directions
between this number and the rational value. `Spec.problem` returns this same number, so no
further transformation is involved.

## Changes from the rejected statement

The previous statement (`previous/Spec.lean`) was rejected by the lint of the decoder
(`previous/REPORT.md`), with two kinds of flags:

- **power** in `Spec.binVal`: `2 ^ rank V P b`. `rank` was written as a sum of indicators
  `Σ_{c'} (if … then 1 else 0)`, which the linter does not recognize as a count, so the
  exponent was not a count.
- **argument** in `Spec.decodeInst`, on all parameters of `Spec.factOf`: `factOf` iterates
  over `List.range (arity V x)`, and `arity` was also a sum of indicators, so the linter
  required the arguments of `factOf` to be fixed.

The only change is in the definitions of `Spec.rank` and `Spec.arity`. Each is now the
cardinality of the same set of elements, `(Finset.univ.filter …).card`, which the linter
recognizes as a count. The values are unchanged: `Spec.rank_eq_sum` and
`Spec.arity_eq_sum` (both by `Finset.card_filter`) give back the former sums, and the
proofs start by rewriting with them. As a result:
- `binVal` is a sum, over the universe, of powers of the fixed base `2` with a count as
  exponent. The exponent is at most the size of the structure, so each power has
  polynomially many digits.
- `factOf` iterates over a range bounded by a count.

The vocabulary, the problem on structures (`Spec.problem`, `Spec.value`), the
well-formedness sentence, the encoder and the decoder are otherwise unchanged. No
`Coding.Budget` recursion and no `Spec.Bound` certificate are needed. The linter now
reports no flag, on either the decoder or the encoder.

## Vocabulary: `Language.aggDb`

The vocabulary is the same for every `q` (`Spec.L q := Language.aggDb`). It is declared with
the library's `fo_language`, with prefix `adb`.

| symbol | arity | meaning in an encoded instance |
|---|---|---|
| `endo` | 1 | root of an entry of the list `Dⁿ` |
| `exo` | 1 | root of an entry of the list `Dˣ` |
| `target` | 1 | root of the fact `f` |
| `relBit` | 1 | a bit of the relation name of the parent root |
| `cell` | 1 | an argument (a constant) of the parent root |
| `numBit` | 1 | a bit of `\|p\|`, where `p/d` (lowest terms) is the constant of the parent cell |
| `denBit` | 1 | a bit of `d` for the parent cell |
| `one` | 1 | the bit is `1` |
| `neg` | 1 | the constant of the cell is negative |
| `child` | 2 | `child x y`: `y` is a child of `x` |
| `lt` | 2 | `lt x y`: `x` and `y` are siblings of the same sort, and `x` comes first |

The first seven unary symbols are the *sorts*. `Spec.sortSym : Fin 7 → …` lists them in the
order above.

## The encoding (`Spec.encoding`, `Spec.Enc`)

### Universe

The listed facts of an instance `I` are `I.endo ++ I.exo ++ [I.fact]` (`Spec.Enc.facts`).
The fact `f` gets its own root, even when it is also an entry of `Dⁿ`, for two reasons:
- `Problem.size` counts `f` separately;
- on invalid instances, `f` need not occur in `Dⁿ`.

The universe `Spec.Enc.Univ I` is a dependent sum. For the `i`-th listed fact `R(a₁,…,a_k)`
it contains:
- one root element;
- `Nat.size R` elements, the bits of `R`;
- for each argument `a_j = p/d` (lowest terms, `d > 0`), one cell element, `Nat.size |p|`
  numerator bits, and `Nat.size d` denominator bits (`Spec.Enc.CellU`).

So the universe has exactly
`Σ_facts (1 + Nat.size R + Σ_args (1 + Nat.size |p| + Nat.size d)) = Problem.size I`
elements (`Spec.Enc.card_univ`). Both polynomial bounds of `Encoding` then hold with
constant `1` and degree `1`.

Repetitions in the lists are kept: each list entry has its own root. This matches
`Problem.size`, which counts every entry.

### Relations (`Spec.Enc.relBool`)

Every element has an address (`Spec.Enc.addr`), and the relations are computed from it:
- **Sorts.** A root is `endo`, `exo` or `target` according to the segment of `facts I` its
  index falls in (`Spec.Enc.Addr.sort`).
- **`child`.** It relates a root to its relation-name bits and to its cells, and a cell to its
  numerator and denominator bits.
- **`lt`.** It orders the relation-name bits of a root by increasing significance, the cells
  of a root by argument position, and the numerator (resp. denominator) bits of a cell by
  increasing significance.
- **`one`.** It holds on the bit `k` of a number `w` exactly when `Nat.testBit w k`.
- **`neg`.** It holds on the cell of a constant `v` exactly when `v < 0`.

### Choices about numbers

- **All numbers are written in binary.** The task says to favor a unary encoding, as the size
  of a marked set, wherever the size bounds allow it. The size bounds allow it for no number
  of an instance:
  - The constants (numerators and denominators) and the relation names are the only numbers.
    `Problem.size` counts each of them by its binary length, so writing one in unary would
    break `card_le`.
  - Argument positions and arities are not numbers of the instance; they are the structure of
    the lists. Positions are given by `lt` among the cells of a root.
- **No capping.**
  - *Constants.* The value `A(D)` depends on the numeric values of the constants (`Min`,
    `Max`, `Avg`, `Qnt_q` of the `i`-th answer components) and on their equalities (joins,
    and constants of the query). So no cap preserves the answer.
  - *Relation names.* A cap at `max(schema names) + 1` would preserve the answer: any fact
    with a larger name makes the instance invalid. But a capped name, written in unary, would
    occupy fewer elements than the `Nat.size R` that `Problem.size` counts. Then `le_card`
    would need padding elements. The binary writing avoids both the cap and the padding.
- **Rationals.** The sign, `|p|` and `d` are written separately, with `p/d` in lowest terms
  (Lean's normal form of `ℚ`). The value is read back as `(±1) · |p| / d`.
- **Relation names in binary rather than one predicate per schema relation.** Facts whose
  relation is not in the schema, or that have the wrong arity, can then be encoded as they
  are. Invalid instances are therefore encoded honestly, like valid ones, with no junk marker.
  Their count is `0` both in `Problem.count` and in `Spec.problem`, which reads the same
  invalid instance back. The vocabulary also does not depend on `q`.

## The counting problem (`Spec.problem`)

The counting problem is defined on every structure. A finite structure is read through its
relations, collected as Boolean functions in a `Spec.View`.

- **Reading numbers.**
  - `rank P c` is the number of elements satisfying `P` that are `lt`-before `c`. It is
    defined as the cardinality of that set, `(univ.filter …).card`
    (`Spec.rank_eq_sum` turns it into a sum of indicators for the proofs).
  - `binVal P` is `Σ 2^(rank b)` over the elements `b` that satisfy `P` and are marked `one`.
- **Reading a constant.** `cellVal a` is `(±1) · binVal(numerator bits) / binVal(denominator
  bits)`, with the sign given by `neg`.
- **Reading an argument.** The `j`-th argument of a root, `argVal x j`, is the *sum* of
  `cellVal` over its cells of rank `j`. On a well-formed structure there is exactly one such
  cell. The sum avoids choosing an element.
- **Reading a fact.** `factOf x` is the fact with relation name `binVal(relBits x)` and with
  arguments `argVal x 0, …, argVal x (arity x − 1)`, where `arity x` is the number of cells
  of `x`, defined as the cardinality of the set of these cells (`Spec.arity_eq_sum` turns
  it into a sum of indicators for the proofs).
- **Reading the database.**
  - `endoFacts` and `exoFacts` are the sets of facts of the roots marked `endo` and `exo`.
  - The count (`Spec.value`) is `Problem.count q` of the instance with these sets as lists
    and the fact of the `target` element as `f`.
  - The count is `0` when the number of `target` elements is not one. It is written as a sum
    over the `target` elements, so no element is chosen.
- **Infinite structures** have count `0`.
- **Isomorphism invariance.** Everything is a sum, or a cardinality of a subset, over the
  universe, so the reading is
  invariant under bijections preserving the relations (`Spec.value_comap`,
  `Spec.View.ofStr_comap`).
- **Lists versus sets.** `Problem.count` depends on the lists of an instance only through
  their sets (`Spec.count_congr`), since databases are sets (note 9 of `Problem.NOTES.md`).

## Well-formedness (`Spec.wfSentence`)

`Spec.wfSentence` is a conjunction of eight first-order sentences, written with the
library's `fo%` syntax.

1. `wfSorts`: every element has exactly one of the seven sorts.
2. `wfTarget`: exactly one element is marked `target`.
3. `wfChild`: the only `child` pairs are:
   - a root (`endo`/`exo`/`target`) above a `relBit` or a `cell`;
   - a `cell` above a `numBit` or a `denBit`.
4. `wfParent`: every element that is not a root has exactly one parent.
5. `wfLtSiblings`: `lt` relates only siblings of the same sort.
6. `wfLtOrder`: `lt` is irreflexive and transitive.
7. `wfLtTotal`: `lt` is total on each set of siblings of the same sort.
8. `wfMarks`: only bits are marked `one`, and only cells are marked `neg`.

Every encoded instance satisfies it (`Spec.enc_wf`).

Up to isomorphism, the well-formed structures are the encodings of instances, except for
four kinds of redundancy in the numbers:
- leading zero bits;
- a `neg` mark on a cell whose numerator is `0`;
- numerators and denominators that are not coprime;
- zero denominators. A cell with denominator `0` reads as the constant `0`, by Lean's
  convention `x / 0 = 0`.

Each such structure still reads as a genuine instance, and the decoder returns that instance.
The order of the roots is irrelevant, because the reading is isomorphism-invariant.

The sentence does not require `f ∈ Dⁿ`, `Dⁿ ∩ Dˣ = ∅`, or facts over the schema. These are
the validity conditions of `Problem.Instance.Valid`, under which the count is `0`.
`wfSentence q` and `wellFormed q` do not depend on `q`.

## Faithfulness (`Spec.faithful`)

For every instance `I`, the encoded structure satisfies `wfSentence`, so the restricted
count equals `Spec.problem`. The reading of the encoded structure gives back:
- the facts of the roots (`Spec.Enc.factOf_rootE`): relation names and constants are
  recovered from their bits (`Spec.binVal_enum`, `Spec.sum_testBit`, `Spec.rat_of_parts`);
- the sets `I.endo.toFinset` and `I.exo.toFinset`;
- the fact `I.fact`.

Hence the count is `Problem.count q I` (`Spec.Enc.value_view`). The proof is complete, with
no `sorry` and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Decoding (`Spec.decoding`, `Spec.decodeInst`)

The decoder is a computable function from presented structures (`FinPresentation`) to
instances. It reads the structure exactly as `Spec.problem` does, through
`View.ofRel S.relBool`:
- `Dⁿ` and `Dˣ` are the facts of the `endo` and `exo` roots, in the order of `Fin S.card`;
- `f` is the fact of the `target` root, when there is exactly one;
- otherwise the decoder returns `⟨[], [], R0()⟩`, an invalid instance (`f ∉ Dⁿ = []`), of
  count `0`.

The decoder returns an instance on *every* presented structure, so `total` holds trivially.
`sound` holds against the unrestricted problem (`Spec.decodeInst_count`).

As a check outside the deliverable, the encoder and decoder were run on a small instance with
negative and fractional constants (`#eval`). The universe size was `Problem.size`, and
decoding the encoded structure returned the original lists and fact.

## The statement

    def MainStatement : Prop :=
      ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))

For every aggregate query of the fixed part, the problem restricted to well-formed
structures is `#P`-hard under the library's one-call reductions. A one-call reduction is a
first-order interpretation followed by a post-processing term.
