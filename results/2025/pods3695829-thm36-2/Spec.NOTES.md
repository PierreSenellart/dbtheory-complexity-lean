# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.6 (2) of the paper (“`WhyMultiplicity_NR[Dat]` is
PSPACE-complete in data complexity”) for the problem family of `Problem.lean`, with the
DescriptiveComplexity library. The fixed part is the Datalog query `q : Problem.Param`; all
declarations of the namespace `Spec` take it as first argument.

```lean
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.PSPACE) ∧
  (∃ q, DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q))
```

`MainStatement` is stated, not proved. Everything else (`encoding_size`, `faithful`,
`decoding`, and the lemmas behind them) is proved, with no `sorry` and no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`; `scripts/check.sh` passes.

## Vocabulary `Spec.L q`

The vocabulary depends on the query. It is relational and has finitely many symbols
(`Spec.Rel q`). Below, `p` ranges over the extensional predicates `edb(Σ)` of `q`
(`Spec.edbPreds q`, a computable `Finset ℕ`), and `ar(p)` is the arity of `p` in `Σ`
(`Spec.arity q p`, which is well defined by `Param.arity_consistent`).

| symbol | arity | meaning on an encoded instance |
|---|---|---|
| `db p` | `ar(p)` | `db p (c̄)` iff the fact `p(c̄)` is in `D` |
| `bag p` | `ar(p)` | `bag p (c̄)` iff `p(c̄) ∈ D'`, i.e. the bag has a pair `(p(c̄), k)` |
| `bit p` | `ar(p) + 1` | `bit p (c̄, x)` iff `x` is the bit position of index `j` and bit `j` of `μ(p(c̄))` is 1 |
| `ans` | `ar(R)` | `ans (c̄)` iff `c̄ = t̄` |
| `pos` | 1 | the bit positions |
| `le` | 2 | the order of the bit positions (index order) |
| `junk` | 1 | the mark of instances that the vocabulary cannot represent (see below) |

Predicate names never appear as elements: since `q` is fixed, each extensional predicate is
its own group of relation symbols. Intensional predicates do not occur in the input
(`D` is over `edb(Σ)`), so they have no symbols. If `ar(R) = 0`, `ans` is a nullary relation.

## Changes from the previous statement

The previous statement was rejected by the lint of the encoder with one flag:
`iteration bound` on `List.ofFn x` in `Spec.encoding`. The field `relBool` turned the tuple
`x : Fin n → Univ I` into a list with `List.ofFn` for an arbitrary arity `n`, which the
linter does not recognize as a count. The only change is in the encoder. `relBool` is now
`Spec.encFn`, which matches on the relation symbol before building the list, so that every
`List.ofFn` is taken over an arity that depends on the query `q` only. The encoded relations
are unchanged: `Spec.encFn_eq` states `encFn q I R x = encList q I R (List.ofFn x)`. The
structure instance `Spec.encStr` is restated with `encFn` so that it is the structure of the
encoding, and `Spec.relMap_univ` is now proved from `encFn_eq`. The vocabulary, the problem on
structures, the well-formedness sentence, the decoder and all other proofs are those of the
previous statement.

## Universe and relations of the encoding (`Spec.encoding q`)

For an instance `I`, the universe is `Spec.Univ I = {c // c ∈ consts I} ⊕ Fin (size I + 1)`:

* **one element per constant** of `I`, i.e. per natural number occurring as an argument of a
  fact of `D`, of `t̄`, or of a fact of the bag (`Spec.consts`);
* **`size I + 1` bit positions**, ordered by `le` along their index.

The relations are computed by `Spec.encFn` on the tuple of arguments. It first matches on
the relation symbol. In each case, the arity of the symbol is fixed by `q` (`ar(p)`,
`ar(p) + 1`, `ar(R)`, 1 or 2), and the tuple is turned into a list of that length
(`List.ofFn`, or the explicit list `[x 0]`, `[x 0, x 1]`). The relation is then
`Spec.encList` on that list (`Spec.encFn_eq`); the arguments of
`db p`, `bag p`, `ans` and the first `ar(p)` arguments of `bit p` must be constant elements
(never positions). The encoder is a plain computable `def`; the check script compiles it.
Equality of constants is the only thing the problem depends on, so a constant is represented
by an element, and its numeric value is not represented at all.

### Multiplicities: binary, not unary

Multiplicities are written in **binary** over the bit positions. For a pair `(p(c̄), k)` of
the bag, `bit p (c̄, x_j)` holds iff `Nat.testBit k j`. The structure is read back with the
library's `DescriptiveComplexity.binNum`: the place value of a position is `2 ^ r`, where `r`
is the number of positions strictly below it for `le`.

The task asks for unary encodings (the number as the size of a marked set) wherever the size
bounds allow it, possibly after capping the number by a polynomial bound when capping does not
change the answer. Neither is possible here:

* `Problem.size` counts a multiplicity by its bit length, as the paper does (“`k` is a
  positive integer encoded in binary”). A unary encoding of `k` would need `k` elements, and
  that violates the `card_le` bound of `Encoding`.
* Capping changes the answer. Non-recursive proof trees can have exponentially many leaves,
  so yes-instances can carry exponential multiplicities. For example, take the rules
  `P(x) :- S(x, y), P(y), P(y)`, `P(x) :- E(x)`, `R(x) :- P(x)` and the database
  `S(1, 2), …, S(n−1, n), E(n)`. The non-recursive proof tree of `R(1)` has `2^(n−1)` leaves
  labeled `E(n)`, so the bag with `μ(E(n)) = 2^(n−1)` (and the matching powers of two for the
  `S` facts) is a yes-instance. The instance has size `O(n log n)`. Replacing `2^(n−1)` by its
  minimum with a polynomial bound gives a no-instance.

`size I + 1` positions are enough: every multiplicity `k` of the bag has
`Nat.size k ≤ numSize k ≤ size I`, so `k < 2 ^ (size I + 1)` (`Spec.lt_two_pow_of_bag`).

### Size bounds

`Nat.card (Univ I) = |consts I| + size I + 1`, and `|consts I| ≤ size I`, since each constant
occurrence counts at least 1 in `Problem.size` (`Spec.card_consts_le`). So
`size I ≤ card ≤ 2 (size I + 1)`: both bounds of `Encoding` are linear (`card_le`, `le_card`).
The `size I + 1` positions also account for the bit lengths of constants and predicate names.
`Problem.size` counts those, but a single element or relation symbol represents them, so
without the positions the `le_card` (no compression) bound could fail. `encoding_size` is
`rfl`: the declared size is `Problem.size`.

### The junk mark

`Problem.Instance` carries arbitrary data. Some violations of the input restrictions
(`Problem.WellFormed`) cannot be written with the symbols of `L q`. These are collected in
`Spec.Representable q I`:

* every fact of `D` is over `edb(Σ)` with the right arity (a fact with another predicate or
  arity has no symbol);
* `t̄` has the arity of `R` (`ans` has fixed arity);
* every fact of the bag is over `edb(Σ)` with the right arity;
* the bag is functional, i.e. no fact has two multiplicities (`bit p` can hold only one
  number per fact).

When `Representable q I` fails, the encoder sets `junk` on every element. Otherwise `junk` is
empty. Such instances are no-instances: `Representable` follows from `Problem.WellFormed`.
`wfSentence` excludes junk structures, so `faithful` holds for them.

The other input restrictions are represented faithfully in the structure, not flagged:
`t̄ ∈ dom(D)^ar(R)`, `D' ⊆ D` and `μ > 0` can be violated by an encoded structure, and
`wfSentence` checks them.

## The problem on structures (`Spec.problem q`)

`Spec.sInst q A` reads a structure `A` as instance data whose constants are the elements of
`A`:

* the database is the facts `p(ȳ)` with `p ∈ edb(Σ)` and `db p (ȳ)`;
* the candidate tuples are the tuples in `ans`;
* the facts of the bag are the `p(ȳ)` with `bag p (ȳ)`;
* the multiplicity of `p(ȳ)` is `binNum le pos (fun x => bit p (ȳ, x))`.

`problem q` holds of `A` when, for some tuple `t̄` in `ans`, `R(t̄)` has a non-recursive
proof tree w.r.t. this database and `Σ` whose bag support is this bag (`Spec.Inst.Yes`). The
leaf labels must be exactly the bag facts, each occurring as many times as its multiplicity.

Proof trees, non-recursiveness and bag supports are restated in `Spec` for an arbitrary
constant type `α` (`GFact`, `GTree`, `GOccurs`, `GNonRec`, `Inst.IsPT`, `Inst.BagEq`). They
follow `Problem.lean` constructor for constructor: labels in `base(D, Σ)`, leaves in `D`, a
rule application per inner node with children in body order, and no label repeated below
itself. With `α = ℕ` they agree with `Problem.InWhyMultNR` (`Spec.inWhyMultNR_iff`, through
`Spec.cInst`). Isomorphism invariance holds because the notions transport along renamings of
constants (`Spec.Inst.Yes.map`).

Choices in this definition:

* `problem` alone asks for *some* tuple in `ans`; `wellFormed` asks that there be exactly
  one, so on `wellFormed ⊓ problem` the tuple is determined.
* `problem` does not look at `junk`, at the sort conditions, or at linearity of `le`. These
  are well-formedness conditions, kept in `wfSentence`.
* The input restrictions `t̄ ∈ dom(D)`, `D' ⊆ D` and `μ > 0` are both in `wfSentence` and
  implied by the existence of the proof tree. The root label must be in `base(D, Σ)`; every
  bag fact must be a leaf, hence a fact of `D`, with a positive number of occurrences.

## Well-formedness (`Spec.wfSentence q`, `Spec.wellFormed q`)

`wfSentence q` is a single first-order sentence over `L q`. It is a conjunction of twelve
sentences; finite conjunctions and disjunctions range over `edb(Σ)` and over argument
positions, which are fixed by `q`. Its meaning is the structure `Spec.WF q A`
(`Spec.realize_wfSentence`):

1. no element is marked `junk`;
2. `le` relates positions only, and is reflexive on positions, transitive, antisymmetric, and
   total on positions (a linear order of the positions);
3. some tuple is in `ans`, and any two tuples in `ans` are equal;
4. the elements of the `ans` tuple are not positions, and each occurs in some `db p` tuple
   (`t̄ ∈ dom(D)^ar(R)`);
5. the arguments of `db p` are not positions;
6. every `bag p` tuple is a `db p` tuple (`D' ⊆ D`), and has a bit set at some position
   (`μ > 0`);
7. `bit p (ȳ, z)` implies `bag p (ȳ)` and `pos(z)`.

Item 3 is the representation of the single tuple `t̄`. Items 4 and 6 are the paper's input
restrictions on `t̄` and on the bag. Items 1, 2, 5 and 7 cut out the structures that are
shaped like encodings: no junk, positions ordered linearly, constants and positions not
mixed, bits only for bag facts and only at positions. The encoding of every well-formed
instance satisfies all of them (`Spec.wf_enc`). `wellFormed q` is
`DecisionProblem.ofSentence (wfSentence q)`. It is `noncomputable` only because Mathlib's
`Formula.iAlls`/`iInf`/`iSup` are; this concerns no data of the encoder or the decoder.

## Faithfulness (`Spec.faithful q`)

For every instance `I`: `Problem.IsYes q I ↔ (wellFormed q ⊓ problem q) (encoding of I)`.
On representable instances, the instance and its encoding have the same answer
(`Spec.yes_enc_iff`), and the encoding of a well-formed instance is well-formed. On the
others, both sides are false.

## Decoding (`Spec.decoding q`)

`Spec.decode` is computable. On a presentation (`FinPresentation`, elements `Fin n`) it
returns `none` if `n = 0`, or if the number of tuples in `ans` is not exactly 1. Otherwise it
returns the instance with:

* constants `0, …, n − 1`, the element `i` being read as the constant `i`;
* `D` = the facts `p(ȳ)` with `db p (ȳ)`, for `p ∈ edb(Σ)` (`Spec.decDb`);
* `t̄` = the unique tuple in `ans`;
* the bag = the pairs `(p(ȳ), μ)` with `bag p (ȳ)` (`Spec.decBag`). Here `μ` (`Spec.numB`)
  is the sum of `2 ^ rank(x)` over the positions `x` with `bit p (ȳ, x)`, and `rank(x)` is
  the number of positions strictly below `x` for `le`. This is the `Finset` form of the
  `binNum` used by `problem`.

Soundness (`Spec.decode_sound`) holds for every presentation that decodes, well-formed or
not: the decoded instance is a yes-instance of `Problem.IsYes q` iff the presentation is a
yes-instance of `problem q`. Totality (`Spec.decode_total`) holds on nonempty well-formed
presentations, which have exactly one `ans` tuple. Positions that occur as arguments of
`db`, `bag` or `ans` in a non-well-formed presentation are read as constants like any other
element, and the decoder never inspects `junk`.

## Other choices

* The encoder represents the constants of the bag facts as elements even when those facts are
  not in `D`. This keeps an instance violating `D' ⊆ D` representable, and lets `wfSentence`
  exclude it, rather than the junk mark.
* The encoded `junk` relation marks every element. The universe is never empty, since it
  always has `size I + 1 ≥ 1` positions.
* Elements that occur in no relation (e.g. a position with no bit set) carry no meaning; in a
  decoded presentation, elements that occur in no fact are constants outside the active
  domain and play no role.
