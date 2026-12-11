# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15, item 2, first sentence, for the problem
⪯^edit-dist-generalization-existence (`Problem.IsYes`):

    def MainStatement : Prop :=
      DescriptiveComplexity.coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is neither proved nor assumed. Everything else is proved
without `sorry` and without new axioms: `encoding_size`, `faithful`, the size
bounds of `encoding`, and the soundness and totality of `decoding`.

## Vocabulary `Spec.L` (= `Language.cqGen`)

| symbol | arity | meaning |
|---|---|---|
| `isPos p` | 1 | `p` is a position |
| `query e` | 1 | `e` is the canonical example of the query |
| `posEx e` | 1 | `e` is a positive example |
| `negEx e` | 1 | `e` is a negative example |
| `lt p p'` | 2 | position `p` comes before position `p'` |
| `bit x p` | 2 | the bit of rank `p` of the name of `x` is 1 |
| `sym f s` | 2 | the relation symbol of the atom/fact `f` is the name of `s` |
| `factOf f e` | 2 | `f` is an atom/fact of the example `e` |
| `arg f p x` | 3 | the argument of rank `p` of `f` is the name of `x` |
| `tup e p x` | 3 | the entry of rank `p` of the tuple of `e` is the name of `x` |

## The encoder (`Spec.encoding`)

**The query is an example.** A CQ `q(x̄) :- α₁, …, αₙ` is stored as its
canonical example `({α₁, …, αₙ}, x̄)`: its atoms are "facts" and its head is its
"tuple". `exList i` is this canonical example (index 0), then the positive
examples (indices `1, …, |E⁺|`), then the negative ones. So the query, the
positive examples and the negative examples share one representation, and are
told apart by the marks `query`, `posEx`, `negEx`.

**Universe.** `Univ i` is the subtype of `Elem` cut out by the finset
`elems i`. It has four kinds of elements:

* `pos k` for `k < M`: positions. Here `M = numPos i` is the largest of
  * the binary lengths `bitLen n` of all numbers `n` in the instance,
  * the arities of all atoms and facts, and
  * the lengths of the head and of all example tuples.

  The same positions index argument lists, tuples, and bits of names.
* `nm n` for every number `n` occurring in the instance: a relation symbol, a
  variable of `q`, or a value of an example. There is one element per *number*,
  shared by all its occurrences and all three roles. The number is recovered
  from the element by its bits.
* `ex j` for every example of `exList i`, the query included. There is one
  element per list entry, so duplicate examples give duplicate elements.
* `fact t` for every entry of `factPairs i`: the atoms of the query body and the
  facts of all examples, each with the index of its example. There is one
  element per list entry, so duplicates are kept.

**Relations** (`relE`; the encoder `encRel` applies it to the underlying
`Elem`s):

* `isPos` holds on the positions.
* `query` holds on `ex 0`. `posEx` holds on `ex j` for `1 ≤ j ≤ |E⁺|`.
  `negEx` holds on `ex j` for `j > |E⁺|`.
* `lt (pos a) (pos b)` holds iff `a < b`.
* `bit (nm n) (pos k)` holds iff `n.testBit k`.
* `sym (fact t) (nm r)` holds iff the atom of index `t` has relation symbol
  `r`. `factOf (fact t) (ex j)` holds iff that atom belongs to example `j`.
* `arg (fact t) (pos k) (nm n)` holds iff `args[k]? = some n` for that atom.
* `tup (ex j) (pos k) (nm n)` holds iff `tuple[k]? = some n` for example `j`.

Every relation is a `Bool` computation, `decide` on decidable propositions about
lists of naturals, so the encoder is computable. It runs: on a small instance,
encoding, presenting the structure and decoding it gives back exactly the
instance (checked with `#eval` during development).

### Numbers: written in binary, not in unary

The only numbers in an instance are names: relation symbols, variables and
values. `Problem.size` counts them in binary. A unary encoding (a marked set of
`n` elements for the name `n`) is ruled out by the no-padding bound `card_le`.
One relation symbol named `2^N` has size about `N`, but would need `2^N`
elements.

Capping is not available either. Replacing names by their minimum with a
polynomial bound changes the answer: two distinct names above the bound would
be merged.

So every name is written in binary. Its element carries `bit`s on the shared
positions, and the positions are as many as the longest binary length that
occurs. Writing the names exactly, rather than only up to renaming, also means
that the structure determines the instance up to the order and multiplicity of
list entries, so no renaming-invariance of `IsYes` is involved.

### Size bounds (proved in `encoding`)

`encoding.size = Problem.size`, by definition (`encoding_size` is `rfl`).

* `card_le`: `|elems i| ≤ M + |numbers| + |exList| + |factPairs| ≤ 4 · size i`.
  Each of the four terms is at most `size i`.
* `le_card`: `size i ≤ 2 · (|elems i| + 1)³`. Write `size i` as the sum of the
  sizes of the entries of `exList i`. Each example `e` has size at most
  `(1 + |facts e|)(1 + M + M²)`, since every binary length, arity and tuple
  length is at most `M`. This gives
  `size i ≤ (|exList| + |factPairs|)(1 + M + M²)`, and `M`, `|exList|` and
  `|factPairs|` are each at most the number of elements.

## Reading a structure as an instance (`Spec.readWith`)

`build rel U els` reads an `Instance` from any type with `Bool`-valued
relations `rel`. Numbers are computed over the multiset `U` of elements:

* `rank p`: the number of `y` with `lt y p`.
* `nameOf x = Σ_{p : bit x p} 2^(rank p)`.
* `symName f`: the sum of the names of the `s` with `sym f s`.
* A tuple given by `T p x` ("entry at `p` is `x`") has length equal to the
  number of positions carrying an entry. Its entry `k` is the sum of the names
  of the `x` at a position of rank `k`.
* `atomOf f = ⟨symName f, tuple given by arg f⟩`.

Lists are enumerated along `els`:

* The facts of an example `e` are the `atomOf f` for the `f` with `factOf f e`.
* The positive (resp. negative) examples are the elements marked `posEx`
  (resp. `negEx`).
* The query merges all elements marked `query`. Its body is their facts and its
  head is the tuple given by their `tup`.

`readWith rel els = build rel ↑els els`.

The sums (instead of a choice of one element) make the reader total and
independent of the enumeration on every structure. On well-formed structures
each sum has at most one term (see below).

**The problem.** `Spec.problem` holds on `A` iff some enumeration `els` of `A`
without repetition reads a yes-instance:
`∃ els, els.Nodup ∧ (∀ x, x ∈ els) ∧ IsYes (readWith (classRel A) els)`.
Here `classRel` decides the relations of `A` classically. On infinite types the
problem is false.

* *Isomorphism invariance* holds because reading commutes with relabeling
  (`readWith_map`): an isomorphism carries an enumeration of `A` to one of `B`
  that reads the same instance.
* *Enumeration independence* (`readWith_instEq`): two enumerations without
  repetition give the same multiset `U`, hence the same numbers. Their lists
  differ only in order, so the instances are `InstEq`.

`InstEq i j` says that the heads are equal, the bodies have the same atoms, and
the positive (resp. negative) examples correspond up to `ExEq`: same tuple, same
set of facts. `InstEq.isYes` shows that `IsYes` is invariant under it. Every
notion in `IsYes` depends on bodies and fact lists only through membership, and
on the example lists only through membership.

## Well-formedness (`wfSentence`)

A conjunction of first-order sentences (unfolded in `WFProp`,
`realize_wfSentence`):

1. `lt` relates positions only, and is irreflexive, transitive, and total on
   positions.
2. `bit x p` implies that `p` is a position.
3. `sym` is functional, and every `f` with some `factOf f e` has a symbol.
4. `arg f p x` implies that `p` is a position. It is functional in `x`, and the
   positions used by `f` form an initial segment of `lt`.
5. The same holds for `tup e p x`.
6. Exactly one element is marked `query`.
7. No element carries two of the marks `query`, `posEx`, `negEx`.

On such structures the ranks of positions are `0, …, M − 1`, names are read as
exact binary numbers, every atom has exactly one relation symbol, and every
argument and tuple entry is a single name. In other words, the reading above
involves no junk arithmetic.

Every encoded instance satisfies the sentence (`encoding_wf`). The decoder does
not need it: it is total on all structures, so `wfSentence` only cuts out
structures where the reading is degenerate. It does not try to describe the
exact image of the encoder. Extra unused elements, shared facts, and elements
of several kinds are allowed, and they read as some instance in the natural
way.

**Input conventions of the concrete problem are not in `wfSentence`.**
`Problem.Instance.WellFormed` covers safety, a repetition-free head, a single
arity per relation symbol, and example arities. It is part of `Problem.IsYes`,
and so, through the reader, part of `Spec.problem`. The encoding of an instance
that violates these conventions is a well-formed structure and a no-instance.

## Faithfulness (`faithful`)

`build_enc` reads the encoding of `i` along any enumeration of its elements and
gets back `i` up to `InstEq`:

* the rank of `pos k` is `k`;
* the name of `nm n` is `n`, since `n < 2^M` and `Σ_{testBit n k} 2^k = n`;
* `atomOf (fact t)` is the atom of index `t`;
* the example read at `ex j` is `exAt i j` up to `ExEq`;
* the query, the positive examples and the negative examples correspond.

Together with `encoding_wf`, this gives
`IsYes i ↔ (wellFormed ⊓ problem) (encoding.Univ i)`.

## Decoding (`decoding`)

`dec S = some (readWith S.relBool (List.finRange S.card))`. It reads the
presented structure along `0, 1, …, card − 1` and is computable. It is total on
every presented structure, well-formed or not.

It is sound: `S.relBool` agrees with `classRel` on `Fin S.card`, so `finRange`
witnesses `problem`. Conversely, any other enumeration reads an `InstEq`
instance, which has the same answer.

## Other choices

* `Spec.L` is an `abbrev` for `Language.cqGen`, which is declared with the
  library's `fo_language` command in `FirstOrder.Language`.
* Atoms of the query body and facts of the examples use the same symbols
  (`factOf`, `sym`, `arg`). They are told apart only by the mark of the example
  they belong to.
* Positions are shared across all atoms, tuples and names. Positions are not
  per relation symbol, and arities are not declared separately: as in
  `Problem.lean`, the arity of an atom is the length of its argument list.

## Changes from the previous (rejected) statement

The lint of the encoder flagged one item in the previous statement. In `Spec.elems`, the
positions are enumerated as `Finset.range (numPos i)`. Here `numPos i` is a maximum, taken with
`lmax`, a `foldr` over a list of binary lengths, arities and tuple lengths. The linter does not
recognize such a maximum as a count, so it flagged the range as an "iteration bound".

The only change is a size certificate in the namespace `Spec.Bound`:

    theorem Bound.numPos_le_size : ∀ i : Instance, numPos i ≤ Problem.size i

It is proved by the existing lemma `numPos_le`: every binary length, arity and tuple length is
part of `Problem.size`. `Problem.size` is a count for the linter, so `numPos i` is now one as
well, and `Finset.range (numPos i)` passes the lint. The new theorem has no hypotheses. It needs
no well-formedness hypothesis because it concerns the encoder.

Nothing else was changed:
* the vocabulary `Spec.L`;
* the problem on structures `Spec.problem`;
* the well-formedness sentence `wfSentence`;
* the encoder;
* the decoder.

The decoder was not flagged before, and it is not flagged now.

With this change, `scripts/CodingLint.lean` reports no flag on either side, and
`scripts/check.sh` prints `CHECK PASSED`.
