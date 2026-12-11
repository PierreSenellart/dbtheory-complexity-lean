# Notes on `Spec.lean`

`Spec.lean` states Proposition 7.3 of the paper (claim on `q`: there is a CQ `q` such that
`SVC_q^R` is #P-hard) for the problems of `Problem.lean`. It uses the library
DescriptiveComplexity. The statement is `MainStatement`, which is neither proved nor assumed.
Everything else is proved, and `scripts/check.sh` passes, including the lint of the
encoder and the decoder (`scripts/CodingLint.lean`). The lint flags nothing, on either side.

## Changes from the previous (rejected) statement

The previous statement (`previous/Spec.lean`) was rejected by the lint of the decoder only
(`previous/REPORT.md`). All flags came from two reading functions, `rank` and `arity`. They were
written as sums `∑ p, if … then 1 else 0` over the universe. The lint does not recognize such a
sum as a count, i.e. as a number that is polynomially bounded by the input. Yet these two numbers
were used where a count is required:

* `rank p` as the exponent in `2 ^ rank p`, inside `numVal` (the `power` flag);
* `arity f` as the bound of `List.range (arity f)`, inside `factOf` (the `argument` flags on
  `factOf` and `flagged`). The lint then asked that the structure, its `Fintype` instance, its
  table and the fact element all be fixed, which they cannot be.

The only change is that both are now written as cardinalities of filtered sets:

* `rank p = (Finset.univ.filter fun p' => pos p' && less p' p).card`;
* `arity f = (Finset.univ.filter fun p => pos p && hasArg f p).card`.

These are the same numbers (`Finset.card_filter` turns one form into the other, and the proofs
go through it). The lint recognizes `Finset.card` as a count. So `2 ^ rank p` is a fixed base to a
count, which is a number with at most `card` binary digits. `List.range (arity f)` has at most
`card` elements. The vocabulary, the problem on structures (it computes the same function), the
well-formedness sentence, the encoding and the decoder are otherwise unchanged. No budgeted
recursion (`Coding.Budget`) and no size certificate (`Spec.Bound`) is needed: the decoder has no
recursion, and every bound in it is a cardinality or `S.card`.

## The number computed

The value asked for by `SVC_q^R` is the rational `Sh(Dn, ξ^R_{q,Dx}, α)`. As in `Problem.NOTES.md`,
the problem computes the natural number `Problem.count q I = |Dn|! · Sh(Dn, ξ^R_{q,Dx}, α)`, and
the rational is `count / |Dn|!`. Both directions are computable in polynomial time, since `|Dn|`
is at most the size of the input. `Spec` uses `Problem.count` unchanged.

## Vocabulary (`Spec.L q = Language.shapleyDb`)

The vocabulary is the same for every `q`. The query is fixed, so it is not part of the
structure: the problem compares the relation names and constants read off the structure with
those of `q` (inside `Problem.count`).

| Symbol | Arity | Meaning |
|---|---|---|
| `fact`, `num`, `pos` | 1 | the three sorts: fact elements, number elements, position elements |
| `endo`, `exo`, `alpha` | 1 | flags on a fact element: `f ∈ Dn`, `f ∈ Dx`, `f = α` |
| `less` | 2 | strict linear order on positions; the *rank* of a position is the number of positions below it |
| `bit` | 2 | `bit x p`: the binary digit of weight `2 ^ rank p` of the number `x` is 1 |
| `rel` | 2 | `rel f x`: the relation name of fact `f` is the number `x` |
| `arg` | 3 | `arg f p x`: the argument of index `rank p` of fact `f` is the number `x` |

## Encoding (`Spec.encoding`)

For an instance `I = (Dn, Dx, α)`:

* `allFacts I = {α} ∪ Dn ∪ Dx` (a `Finset`, so each distinct fact appears once);
* `allNums I` = all relation names and all constants of these facts (each distinct number once);
* `numPos I` = the largest arity of a fact in `allFacts I`, or the largest binary length
  (`(Nat.digits 2 n).length`) of a number in `allNums I`, whichever is larger.

The universe is `{f // f ∈ allFacts I} ⊕ {n // n ∈ allNums I} ⊕ Fin (numPos I)`. The relations
are given by the computable `Spec.relBool`:

* `endo`, `exo` and `alpha` hold on the fact element `f` when `f ∈ Dn`, `f ∈ Dx` and `f = α`. A fact
  can carry several flags. In particular α usually shares its element with its copy in `Dn`.
* `less` is `<` on `Fin (numPos I)`;
* `bit n j` is `Nat.testBit n j`;
* `rel f n` holds when `f.rel = n`;
* `arg f j n` holds when `f.args[j]? = some n`.

The declared size is `Problem.size`, so `encoding_size` holds by `rfl`. The size bounds proved
are `card ≤ 3 · (size + 1)` and `size ≤ 4 · (card + 1)^3`. The number of positions is at most the
size, and each fact has size at most `2 · (card + 1)^2`.

### Why binary, and no capping

The only numbers in an instance are relation names and constants. `Problem.size` counts them in
binary, as the paper does.

* A unary encoding, with a marked set of `n` elements for the number `n`, would break `card_le`:
  one fact `R(2^k)` has size `O(k)` but would need `2^k` elements.
* Capping is not possible either. Relation names and constants are identifiers: they are only
  compared for equality, with each other and with the constants and relation names of `q`.
  Replacing `n` by `min(n, B)` would merge distinct constants and change the answer.

So numbers are written in binary over the shared position elements. The universe has at least
one element per distinct number and per bit position, which is what makes `le_card` hold. Arities
are not bounded (the database may use relation symbols outside `q`, of any arity). For that
reason argument indices are positions too, and no fixed-arity relation per database relation is
used.

### What the encoding keeps

The encoding is lossless: the instance can be read back from the structure exactly
(`readCount_enc`: the reading of `encoding I` is `(Dn, Dx, {α})`). No information about the
instance is dropped, not even for facts whose relation symbol does not occur in `q`.

## The problem on structures (`Spec.problem`)

`Spec.problem q` reads an instance off any finite structure and returns `Problem.count q` of it.
The reading (`rank`, `numVal`, `relVal`, `arity`, `argVal`, `factOf`, `flagged`) is written
with sums over the universe, cardinalities of filters of `Finset.univ`, and images of
`Finset.univ`. This makes it invariant under
bijections that preserve the relations, which gives `iso_invariant` (`readCount_equiv`). The
relations enter as a Boolean table (`RelTab`). The problem uses the classically decided table of
the structure. The decoder and the encoding use their computable tables, and the reading is the
same function in all three cases.

* `rank p` = number of `p'` with `pos p' ∧ less p' p` (the cardinality of a filter of the
  universe);
* `numVal x` = Σ over positions `p` with `bit x p` of `2 ^ rank p`;
* `relVal f` = Σ over `x` with `rel f x` of `numVal x`;
* `arity f` = number of positions `p` at which `f` has some argument (also the cardinality of a
  filter);
* `argVal f i` = Σ over positions `p` of rank `i` and `x` with `arg f p x` of `numVal x`;
* `factOf f` = `⟨relVal f, [argVal f 0, …, argVal f (arity f − 1)]⟩`;
* `flagged R` = image under `factOf` of the fact elements flagged `R`.

Conventions on structures that are not well-formed:

* the sums above make each value well defined even when it is ambiguous (for example a fact with
  two `rel` numbers);
* two fact elements denoting the same fact are merged by the image into a `Finset`;
* if the facts flagged `alpha` are not exactly one fact, the count is 0 (`countOf`);
* on an infinite structure, the count is 0.

None of these conventions applies to the restricted problem
`(problem q).restrict (wfSentence q)`, which is 0 on every structure that is not well-formed.

## Well-formedness (`Spec.wfSentence`)

A first-order sentence, written with the library's `fo%` syntax, which is the conjunction of:

1. every element has exactly one of the sorts `fact`, `num`, `pos`;
2. an element has at least one flag `endo`/`exo`/`alpha` iff it is a fact;
3. some element is flagged `alpha`, and at most one is;
4. `less` relates positions only, and it is irreflexive, transitive and total on positions;
5. `bit` ⊆ num × pos, `rel` ⊆ fact × num, `arg` ⊆ fact × pos × num;
6. every fact has exactly one `rel` number;
7. a fact has at most one argument at each position, and its argument positions are downward
   closed;
8. every number is used, as the relation name or an argument of some fact;
9. two numbers with the same bits are equal;
10. two facts with the same `rel` number and the same `arg` relation are equal;
11. every position is at or below a position used by a bit of a number or by an argument of a fact.

These conditions are meant to hold exactly on the structures isomorphic to encodings. Positions
form a linear order. Numbers are determined by their bits, so `numVal` is injective on numbers,
and condition 11 forces exactly `numPos` positions. Facts are determined by their value. The flags
then rebuild `Dn`, `Dx` and `α`. Only one direction is proved in Lean: every encoding satisfies
the sentence (`wf_enc`, through `realize_wfSentence`, which turns the sentence into the
proposition `WF`). The converse is argued on paper only. The library does not need it, because
the decoder is defined on every presentation and decodes every well-formed one.

The conditions of `Problem.Valid` are **not** part of well-formedness: disjointness of `Dn` and
`Dx`, `α ∈ Dn`, and `Dx ⊭ q`. `Problem.Instance` contains instances that violate them (with count
0), and the encoding encodes every `Problem.Instance`. Well-formedness only says that a structure
represents some instance. Validity is part of the count, exactly as in `Problem.count`.

## Decoder (`Spec.decoding`)

`Spec.dec q S` is computable. It runs the same reading on the Boolean table of the presentation
`S`. It returns `none` when the facts flagged `alpha` are not exactly one fact. Otherwise it returns
`(flagged endo, flagged exo, factOf a)`, where `a` is the first element (in the order of
`Fin S.card`) that is a fact flagged `alpha`.

* `sound`: on every presentation it decodes (well-formed or not), the decoded count equals the
  count of the problem;
* `total`: on well-formed presentations it always decodes, since condition 3 together with
  condition 2 gives exactly one `alpha` fact.

The decoded instance has at most `card` facts, each of arity at most `card`, with numbers below
`2^card`. Its size is therefore polynomial in the size of the structure.

The decoder runs in polynomial time in `card = S.card`. It has no recursion. Its loops range over
`Fin S.card` (sums, filters, images, `List.finRange S.card`, and the decision of `∃ x` in
`hasArg`) or over `List.range (arity f)` with `arity f ≤ S.card`. Its numbers are sums of at most
`S.card` powers `2 ^ rank p` with `rank p < S.card`. The lint accepts this form.

## Checks performed

* `scripts/check.sh` prints `CHECK PASSED`, and the lint of the encoder and of the decoder flags
  nothing. The axioms used are `propext`, `Classical.choice` and `Quot.sound` only.
* Outside the project, a scratch file evaluated the encoder and decoder on a small instance. The
  instance was `Dn = {R0(1,2), R0(2,3)}`, `Dx = {R7(2)}`, `α = R0(1,2)`, with the query
  `R0(x,y) ∧ R7(y)`. The encoded universe has 11 elements (3 facts, 5 numbers, 3 positions). The
  decoder applied to a presentation of the encoding (with the elements in a different order)
  returned the same `Dn`, `Dx` and `α`, and the count 2 (`= 2! · 1`). This was rerun after the
change to `rank` and `arity`, with the same result.
