# Notes on `Spec.lean`

`Spec.lean` states Corollary 6.4 of the paper ("the evaluation problem for PGQext is NL
complete", in data complexity) for the problem family of `Problem.lean`. It does so with the
DescriptiveComplexity library, as `MainStatement`. The fixed part `q : Problem.Param` is a
well-formed query over a schema. The measured part `x : Problem.Instance` is a database
`x.db` together with a candidate tuple `x.tuple`.

## Vocabulary (`Spec.L q = Language.pgqDb`)

The vocabulary is the same for every query `q`, and everything that depends on the query is
in `Spec.problem q`. A database that does not match the schema of `q` (wrong number of
relations, or tuples of the wrong length) is still a valid `Problem.Instance`, and
`Problem.IsYes` makes it a no-instance. So the encoding has to represent databases with any
number of relations and tuples of any length. A schema-shaped vocabulary, with one
relation symbol of fixed arity per relation name, could not represent them.

| symbol | arity | meaning |
|---|---|---|
| `val v` | 1 | `v` is a value element |
| `pos p` | 1 | `p` is a position element |
| `tup t` | 1 | `t` is a tuple element |
| `lt p p'` | 2 | `p` comes before `p'` among the positions |
| `bit v p` | 2 | bit number `rank p` of the number written by `v` is `1` |
| `rel p` | 1 | the database has a relation of index `rank p` |
| `inRel t p` | 2 | tuple `t` belongs to the relation of index `rank p` |
| `entry t p v` | 3 | the entry of index `rank p` of tuple `t` is `v` |
| `cand p v` | 2 | the entry of index `rank p` of the candidate tuple is `v` |

Here `rank p` is the number of `lt`-predecessors of `p`.

## Encoding (`Spec.encoding q = Spec.enc`)

The universe of the encoding of `x` is `Univ x = {v // v ∈ vals x} ⊕ Fin (size x) ⊕ Tups x`:

* **Values.** There is one element for each distinct number occurring in a tuple of the
  database or in the candidate tuple (`vals x`).
* **Positions.** There are exactly `Problem.size x` positions, `0, 1, …, size x − 1`, and
  `lt` is their natural order. Every index the instance needs is below `size x`: bit
  indices, relation indices, entry indices and candidate indices (`Spec.lt_two_pow_size`,
  `Spec.db_length_le`, `Spec.length_le_of_mem_db`, `Spec.tuple_length_le`). This choice also
  puts the size of the universe between `size x` and `3 · size x`.
* **Tuples.** There is one element for each pair `(r, t)` with `t ∈ x.db[r]`. A list that
  occurs in two relations gives two tuple elements.

The relations are computed by `Spec.relBool`, a plain computable `def` built from
`Nat.testBit`, list indexing and `Finset` membership.

### How numbers are written

* **Data values** (the entries of tuples and of the candidate tuple) are written **in
  binary**, as the set of positions carrying a `1` bit. A unary encoding (a marked set
  of `v` elements) is impossible. `Problem.size` counts a value `v` by its bit length, so
  a unary encoding would make the universe exponential in the size and break the bound
  `card_le`. Capping is not an option either. Values are compared with each other (selection,
  identifiers, `adom`, the candidate tuple) and with the constants of the query (`c`, labels,
  keys), so replacing a value by a minimum with a bound could make two distinct values
  equal, or a value equal to a constant, and change the answer.
* **Indices and counts** are written **in unary**:
  * The number of relations of the database is the number of positions marked by `rel`.
  * The index of a relation, the index of an entry and the index of a candidate entry are
    each the rank of a position.
  * The length of a tuple is the number of its `entry` facts, and the length of the
    candidate tuple is the number of `cand` facts.

  All of these are bounded by `size x`.

### Size bounds

`encoding_size` holds by `rfl`: the declared size is `Problem.size`, as given. The bounds are
linear:

* `card_le` with constant 3, from `|vals x| ≤ size x` (`Spec.card_vals_le`) and
  `|Tups x| ≤ size x` (`Spec.card_tups_le`). Each value occurrence costs at least one bit,
  and each tuple costs at least one unit.
* `le_card` with constant 1, because there are `size x` positions.

`size x ≥ 1` always holds, so the universe is never empty.

## Decoding (`Spec.decodeWith`)

`decodeWith rb` reads an instance off any finite type with `Bool`-valued relations `rb`. It
works on every finite structure, well formed or not:

* `rank a` is the number of `b` with `lt b a`;
* `value v` is `∑ 2 ^ rank p` over the `p` with `bit v p`;
* the database has as many relations as there are elements marked by `rel`. Relation `r` is
  the set of lists read off the tuple elements `t` with `inRel t p` for some `p` of rank `r`;
* the list described by a binary relation `E` (`entry t · ·` for a tuple, `cand` for the
  candidate) has length equal to the number of pairs in `E`. Its entry `j` is the sum of
  `value v` over the pairs `(p, v) ∈ E` with `rank p = j`.

The decoder is made only of counts, sums and images over `Finset.univ`, so it is invariant
under isomorphism (`Spec.decodeWith_equiv`). It inverts the encoder:
`decodeWith (relBool x) = x` (`Spec.decode_enc`).

## Problem (`Spec.problem q`)

`problem q` holds on a structure `A` when `A` is finite and the instance it stands for
(`decodeStr A`, which is `decodeWith` with the relations decided classically) is a
yes-instance: `∃ _ : Fintype A, Problem.IsYes q (decodeStr A)`. Isomorphism invariance follows
from `Spec.decodeWith_equiv`. The structure itself does not check that the database matches
the schema of `q`; `Problem.IsYes` checks it through `Problem.Conforms`.

## Well-formedness (`Spec.wfSentence q`)

`wfSentence q` is the same first-order sentence for every `q`. It is the conjunction of:

* `wfSorts`: every element is exactly one of value, position, tuple;
* `wfOrder`: `lt` relates only positions, and it is a strict linear order on them
  (irreflexive, transitive, total);
* `wfBits`: `bit` relates a value to a position, and two distinct values differ in some bit
  (distinct value elements write distinct numbers);
* `wfRels`: `rel` marks positions, and the marked positions form an initial segment;
* `wfTuples`: `inRel` relates a tuple to a `rel`-marked position, every tuple belongs to
  exactly one relation, and two distinct tuple elements differ in their relation or in some
  entry;
* `wfEntries`: `entry t p v` relates a tuple, a position and a value. Each tuple has at most
  one value per position, and its positions form an initial segment;
* `wfCand`: the same for `cand`. There is at most one value per position, and the positions
  form an initial segment.

Every encoded structure satisfies the sentence (`Spec.enc_wfSorts`, …, `Spec.enc_wfCand`,
used in `Spec.faithful`), so no instance is encoded as junk. Two conditions are not imposed,
because they are not needed to read an instance back:

* every value element occurs in some entry;
* the top position is used.

A well-formed structure can therefore have extra positions and unused values. Such a
structure decodes to the instance obtained by ignoring them.

## Faithfulness and decoder

* `Spec.faithful`: for every instance `x`, `IsYes q x` holds iff the encoding of `x` is well
  formed and satisfies `problem q`. The proof shows that the encoding satisfies `wfSentence`
  and decodes back to `x`.
* `Spec.decoding`: the decoder is the computable `decodeWith S.relBool` on a presented
  structure `S`. It returns `some` on every presentation, so `total` holds by `rfl`.
  `sound` holds because `problem q` is defined through the same decoding: the decoded
  instance is a yes-instance exactly when the presented structure satisfies `problem q`.
