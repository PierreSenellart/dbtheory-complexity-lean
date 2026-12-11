# Notes on `Spec.lean`

Result: Kolaitis, Pardal, Virtema, Wijsen, *Rewriting Consistent Answers on Annotated
Data* (PODS 2025), Corollary 5.2, second item. For every fixed part `q : Problem.Param`
(a closed self-join-free CQ, one key per relation, `ε ≥ 1`, a strong cycle in the attack
graph, and a solver `solve` of APPROX(q, Σ, ε)), the problem "the instance is valid and
`solve` returns `0` on it" is NP-hard under first-order reductions. The statement is

    def MainStatement : Prop :=
      ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)

`MainStatement` is stated, not proved. Everything else (encoding size bounds,
`encoding_size`, `faithful`, `decoding`) is proved without `sorry` and without new axioms.
The axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## The requirement that drives the encoding: write the instance down exactly

`Problem.IsYes q D` is `Valid q.q D ∧ q.solve D = 0`, and `solve` is an arbitrary function
on `Problem.Instance`. The only constraint is admissibility on valid instances. So the
answer can depend on anything in the instance: the actual values of the constants (not
just their equality pattern), the order of the list of facts, and the exact annotations.
A decision problem on structures is invariant under isomorphism, and `faithful` has to hold
for every `q`. So two instances whose encodings are isomorphic must get the same answer
from every admissible solver. Because of this, the encoding writes the instance down
exactly, up to one cap (below) that cannot change the answer:

* the list of facts, in its order;
* for each fact `(R, t, n)`: the relation symbol `R` (capped), the tuple `t` with its
  length and the order of its entries, every entry of `t` exactly, and the annotation `n`
  exactly.

## Vocabulary (`Spec.L q`, `Spec.Sym`)

`L q` is the same for every `q` (`Spec.lang`). Its relation symbols are:

| symbol | arity | meaning on an encoding |
| --- | --- | --- |
| `le` | 2 | the linear order of the universe (the order of `Fin`) |
| `fact j` | 1 | `j` is the index of a fact of the list |
| `rel j k` | 2 | `k < min R (bound q)`, for the relation symbol `R` of fact `j` |
| `arg j i` | 2 | the tuple of fact `j` has an entry at position `i` |
| `argBit j i p` | 3 | bit `p` of the entry at position `i` of the tuple of fact `j` is `1` |
| `annBit j p` | 2 | bit `p` of the annotation of fact `j` is `1` |

Elements of the universe have no fixed roles. Each element is a fact index, a tuple
position, a counter for `rel`, and a bit position, all at once. Its value in each role is
its rank in `le`, and as a bit position its place value is `2 ^ rank`. This is the
usual way to represent numbers and indices over an ordered structure. It is also how the
library's tutorial encodes probabilistic databases, where the constants double as bit
positions.

## The encoding (`Spec.encoding q`)

* Universe of `D`: `Fin (univSize q D)` with `univSize q D = Problem.size D + bound q`,
  ordered by `le` as `Fin` is. `relBool` is the computable function `Spec.relB`, and
  `Spec.factAt` reads the `j`-th fact (`(0, [], 0)` past the end of the list).
* **Unary numbers** (the size of a marked set), wherever the size bounds allow it:
  * the number of facts: the facts are the indices `j < length`, marked by `fact`;
  * the length of each tuple: the positions `i < length t`, marked by `arg j ·`;
  * the relation symbol `R` of each fact, **capped**: `rel j k` for
    `k < min R (bound q)`.
* **The cap on relation symbols.** In general `R` cannot be written in unary, because its
  size counts its binary length. The encoder replaces it by `min R (bound q)`, where
  `bound q = maxRel q.q + 1` is one more than the largest relation symbol of the query.
  This bound is a constant for each fixed part, so it is polynomial in the size. The cap
  does not change the answer (`Spec.isYes_capInst_iff`):
  * a valid instance uses only relation symbols of `q`, which are all below the cap, so it
    is unchanged;
  * an invalid instance stays invalid, because the capped value `bound q` is not a
    relation symbol of `q`;
  * so `IsYes q (capInst q D) ↔ IsYes q D`.
* **Binary numbers.** The entries of the tuples and the annotations are written in binary
  (`argBit`, `annBit`) and are not capped. Capping them could change the answer: `solve`
  is arbitrary, and admissibility itself depends on the annotations. In the same way,
  capping the constants could change the answer, because `solve` can tell any two
  instances apart. Their sizes count their binary lengths, so a unary representation
  would break the size bounds.
* **Why the universe has `size D + bound q` elements.** Every number `x` of the instance
  satisfies `x < 2 ^ numLen x ≤ 2 ^ size D`, so its bits fit on the universe. The number
  of facts and the tuple lengths are at most `size D`. The `rel` counters need up to
  `bound q` elements. The universe is no smaller than `size D`, so `le_card` holds even
  though a capped relation symbol loses its binary length. Unused elements are padding,
  as in the library's binary subset-sum encoding, whose bit positions also run up to the
  size.
* Size bounds: `card = size + bound q ≤ bound q · (size + 1)` (`card_le`, linear) and
  `size ≤ card` (`le_card`, linear).
* `encoding_size : (encoding q).size = Problem.size` holds by `rfl`.

## Reading a structure (`Spec.readNat`)

`readNat q S` reads an instance from a presentation `S` (`FinPresentation`, universe
`Fin S.card`), taking `le` to be the order of `Fin`:

* number of facts: the number of elements marked by `fact`;
* fact `j`:
  * its relation symbol: the number of `k` with `rel j k`;
  * its tuple: as many entries as `i` with `arg j i`, where entry `i` is
    `∑ {2 ^ p | argBit j i p}`;
  * its annotation: `∑ {2 ^ p | annBit j p}`.

It is computable (`Finset` counts and sums over `Fin`). `Spec.readNat_presOf` proves that
reading the encoding of `D` gives back `capInst q D`.

## The problem (`Spec.problem q`)

    problem q A :↔ ∃ S : FinPresentation (L q), Sorted q S ∧ Nonempty (A ≃[L q] Fin S.card) ∧
                     Problem.IsYes q (readNat q S)

where `Sorted q S` says that `le` in `S` is the order of `Fin`. In words: `A` is finite,
`le` is a linear order on it, and the instance read from `A` along that order is a
yes-instance. Isomorphism invariance holds by composing isomorphisms. The reading does not
depend on the chosen sorted presentation (`Spec.readNat_eq_of_equiv`): an isomorphism
between two sorted presentations is order-preserving, so it is the identity
(`StrictMono.eq_id`).

On an encoding, `problem q (encoding q).Univ D ↔ IsYes q D`
(`Spec.problem_encoding_iff`, from `readNat_presOf` and `isYes_capInst_iff`).

## Well-formedness (`Spec.wfSentence q`, `Spec.wellFormed q`)

`wfSentence q = wfOrder q ⊓ wfShape q ⊓ wfRelBound q`, a first-order sentence. The first
two parts are written with the library's `fo%` syntax.

* `wfOrder`: `le` is reflexive, transitive, antisymmetric and total, i.e. a linear order.
* `wfShape`:
  * `fact` is an initial segment of `le`;
  * for each `j`, `rel j ·` and `arg j ·` are initial segments of `le`;
  * `rel j k → fact j` and `arg j i → fact j`;
  * `argBit j i p → arg j i` and `annBit j p → fact j`.
* `wfRelBound`: for no `j` are there `bound q + 1` pairwise distinct `k` with `rel j k`.
  It is written as `∀ j, ¬ ∃ k₀ … k_{bound q}` (an `iExs` over `Fin (bound q + 1)`) of the
  pairwise disequalities (an `iInf` over the pairs of distinct indices) and of the atoms
  `rel j kᵢ`.

**What "representing an instance" means here.** The structures satisfying the sentence are
exactly the structures that list facts, tuple positions and relation counters as initial
segments of a linear order, carry bits only where an entry or an annotation exists, and
have at most `bound q` counters per fact. Each such structure is read by `readNat` (after
sorting) as one instance `D`, whose relation symbols are all at most `bound q`, so capping
leaves them unchanged. The structure is then the encoding of `D`, up to the number of
padding elements: the encoding has exactly `size D + bound q` elements, while a
well-formed structure may have any number of elements large enough to hold the bits it
uses. This padding freedom is deliberate. Requiring exactly `size D + bound q` elements
would mean comparing the cardinality of the universe with a sum of bit lengths, which is
not first-order. For a well-formed structure on `n` elements, the instance it represents
has size polynomial in `n`: every number is below `2 ^ n`, so its length is at most `n`,
and there are at most `n` facts with at most `n` entries each.

Proved in Lean:
* every encoding satisfies the sentence (`Spec.wellFormed_encoding`);
* the decoder below is total on **every** presented structure, and sound on every one of
  them.

The informal description of what the sentence cuts out (the paragraph above) is not
proved in Lean. No proof obligation depends on it, because the decoder does not rely on
well-formedness.

## Faithfulness (`Spec.faithful`)

`IsYes q D ↔ (wellFormed q ⊓ problem q) ((encoding q).Univ D)`. This follows from
`wellFormed_encoding` and `problem_encoding_iff`. It holds for every instance, valid or not.

## The decoding (`Spec.decoding q`)

`dec q S` is a computable function on presentations:

1. Decide whether `le` is a linear order on `Fin S.card` (`IsLin`, a decidable
   proposition over `Fin`).
2. If it is:
   * compute the rank of each element, i.e. the number of elements strictly below it in
     `le` (`rankN`);
   * relabel the presentation so that element `i` is the element of rank `i`
     (`unrank`, via `List.find?`, giving `sortPres`);
   * read the instance with `readNat`.
3. If it is not, return the empty instance `⟨[]⟩`. It is not valid (it has no fact with a
   non-zero annotation), so it is a no-instance. Such a structure is also a no-instance of
   `problem q`, because `problem q` forces `le` to be linear (`isLin_of_problem`).

Properties proved:
* `sound`: on a linear `le`, the relabeling is an isomorphism onto a sorted presentation
  (`sortIso`, `sorted_sortPres`), so the decoded instance is the one `problem q` reads.
  Otherwise both sides are false.
* `total`: `dec` always returns `some`, on every presentation, so in particular on the
  well-formed nonempty ones.

The decoder runs in polynomial time: ranks are counts, and the relabeled table is computed
pointwise. That is not enforced by the library. A scratch run (not part of the files)
decoded the encoding of `[(5, [3, 10], 2), (7, [10, 3], 1), (1000, [6], 9)]`, and the same
encoding with its universe relabeled in reverse order, for a query with relation symbols 5
and 7. Both gave `[(5, [3, 10], 2), (7, [10, 3], 1), (8, [6], 9)]`: the relation symbol
1000 was capped to `bound q = 8`.

## Other choices

* `L q` does not depend on `q`, but the encoding does, through the cap `bound q`.
* The universe always has at least `bound q ≥ 1` elements, so encodings are nonempty, even
  for the empty list of facts.
* On structures that are not well-formed but have a linear `le`, `problem q` still reads an
  instance, using counts of marked elements. For example, if `fact` marks `m` elements,
  the instance has `m` facts, read at indices `0, …, m-1`. This only fixes the meaning of
  `problem q` outside `wellFormed q`, and `MainStatement` is about `wellFormed q ⊓ problem q`.
* Encoder and decoder are plain computable `def`s, with no `implemented_by`, `extern`, or
  `partial`. `wfSentence`, `wellFormed` and the sentence parts are `noncomputable`,
  because Mathlib's finite conjunctions and quantifier blocks of formulas are.
