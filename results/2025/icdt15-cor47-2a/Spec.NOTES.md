# Notes on `Spec.lean`

`Spec.lean` states Corollary 4.7(2), first sentence, of ten Cate, Kolaitis, Lutz, *Query
Repairs*, for inputs whose examples are all positive. The concrete problem is the one of
`Problem.lean` (`Problem.Instance`, `Problem.size`, `Problem.IsYes`). The statement is

```lean
def MainStatement : Prop := DescriptiveComplexity.NEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
```

It is neither proved nor assumed. Everything else is proved without `sorry` and without new
axioms. `scripts/check.sh` prints `CHECK PASSED`.

## Overview of the declarations

| Declaration | Content |
|---|---|
| `Language.codGen`, `Spec.L` | The vocabulary (below). |
| `Spec.U x` | The universe of the encoding of `x`. |
| `Spec.relBool x` | The encoder: the relations of the encoding, as `Bool`-valued functions. |
| `Spec.encoding` | The bundled `Encoding L Problem.Instance`, with `size := Problem.size`. |
| `Spec.encoding_size` | `encoding.size = Problem.size`, by `rfl`. |
| `Spec.Reads A x` | The structure `A` represents the instance `x` (below). |
| `Spec.problem` | The structures that represent a yes-instance. |
| `Spec.WFProp A`, `Spec.wfSentence` | The well-formedness condition, as a Lean proposition and as a first-order sentence. `Spec.realize_wfSentence` proves that they agree. |
| `Spec.wellFormed` | `DecisionProblem.ofSentence wfSentence`. |
| `Spec.faithful` | `encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`. |
| `Spec.decode`, `Spec.decoding` | The computable decoder and the bundled `Decoding L wellFormed Problem.IsYes problem`. |
| `x0`, `x1`, `pres0`, `pres1`, `pres1NoOrder` | Small instances and presented structures. `#guard`s run the encoder and the decoder on them. |

`Spec.lean` also derives `DecidableEq` for `Problem.Atom`, `Problem.DataExample`,
`Problem.CQ` and `Problem.Instance` (`deriving instance`). `Problem.lean` itself is unchanged.
The encoder needs these instances for list membership and `Finset`s of facts, and the decoder
needs them for counting and for `Finset.image`.

## The vocabulary

`Language.codGen` is declared with the library's `fo_language` command. Every element has
exactly one of six sorts:

| Symbol | Arity | Meaning |
|---|---|---|
| `idx i` | 1 | `i` is an *index*. Indices serve both as bit positions and as list positions. |
| `num n` | 1 | `n` is a *number* occurring in the instance. |
| `qatom a` | 1 | `a` is an entry of the body of `q`. |
| `catom a` | 1 | `a` is an entry of the body of the candidate `q'`. |
| `ex e` | 1 | `e` is an entry of the list of positive examples. |
| `fact f` | 1 | `f` is a fact of the database of an example. |
| `lt i j` | 2 | The index `i` comes before the index `j` (a strict linear order on the indices). |
| `bit n i` | 2 | Bit `rank i` of the number `n` is `1`. |
| `rel a n` | 2 | The atom or fact `a` has relation symbol `n`. |
| `qhead i n` | 2 | The answer variable of `q` at position `rank i` is `n`. |
| `chead i n` | 2 | The answer variable of `q'` at position `rank i` is `n`. |
| `factOf f e` | 2 | The fact `f` belongs to the database of the example `e`. |
| `arg a i n` | 3 | The argument at position `rank i` of the atom or fact `a` is `n`. |
| `tup e i n` | 3 | The entry at position `rank i` of the tuple of the example `e` is `n`. |

Here `rank i` is the number of indices before `i` in the order `lt`.

## The encoding

### Universe

For an instance `x`, the universe `U x` is the disjoint sum of the following parts:

1. **Indices** `Fin (bnd x)`. Here `bnd x` is the maximum of the bit lengths `Nat.size n` of
   all numbers `n` of `x`, and of the lengths of all lists of numbers of `x`. These lists are
   the heads of `q` and `q'`, the argument lists of all atoms and facts, and the tuples of the
   examples. Index `k` is the bit position `k` and the list position `k`.
2. **Numbers** `{n // n ∈ nums x}`: one element per *distinct* natural number occurring
   anywhere in `x`. A number may be a relation symbol, a variable of `q` or `q'`, or a value
   of an example. Different roles of the same number share one element, because numbers are
   compared by value only. This also matches the concrete semantics: relation symbols of
   `q''` and of data examples are compared with those of `q` by value.
3. **Atoms of `q`** `Fin x.q.body.length`: one element per *entry* of the list, duplicates
   included.
4. **Atoms of `q'`** `Fin x.cand.body.length`, likewise.
5. **Examples** `Fin x.pos.length`: one element per entry of the list of positive examples,
   duplicates included.
6. **Facts** `Σ k : Fin x.pos.length, {f // f ∈ x.pos[k].facts}`: one element per fact of
   each example entry. Facts form a `Finset`, so there are no duplicates within an example.

### Relations

The relations are the meanings listed in the table above:

- `lt` is the order of the indices `0, …, bnd x - 1`.
- `bit n k` holds iff `n.testBit k`.
- Lists of numbers are relations from indices to numbers: position `k` holds the number `m`
  iff `l[k]? = some m`.

The encoder `relBool` computes them with `Option`-valued "views" of an element (`idxOf`,
`numOf`, `atomOf`, `exOf`, `factEx`). It is a plain computable `def`.

### How numbers are represented, and why not in unary

Every number of a concrete instance is a *name*: a relation symbol, a variable, or a database
value. Its size in `Problem.size` is its binary length `numSize n = ⌊log₂ n⌋ + 1`.

- **Unary is impossible.** A unary encoding of a name `n` (a marked set of `n` elements) would
  make the universe exponential in the size, so the no-padding bound `card_le` would fail.
- **Capping is not allowed.** Capping a name at a polynomial bound would identify distinct
  names, which changes the answer. The task permits a cap only when it leaves the answer
  unchanged.
- **Renaming is not enough.** Renaming the names to small numbers without keeping their bits
  would make the universe too small: a single variable called `2^1000` has size more than
  1000. The no-compression bound `le_card` would then fail.

So numbers are written in binary. A number element carries its bits through `bit`, along the
ordered indices. The number of indices, `bnd x`, is the largest bit length or list length
needed; it is not padded.

What *is* in unary are the **lengths** of lists. The arity of an atom, the length of a head
and the length of a tuple are each the size of a set of index positions. The multiplicities
of atoms and examples are the sizes of sets of elements.

### Order of the lists

- **Ordered.** The heads, the argument lists and the tuples are ordered by the index positions.
- **Not ordered.** The bodies of `q` and `q'` and the list of examples are represented with
  their multiplicities but *without their order*.

`Problem.IsYes` depends only on which atoms and examples occur (`Spec.isYes_similar`: it is
invariant under reordering these three lists). The multiplicities are kept so that the encoding
stays polynomially related to `Problem.size`, which counts every list entry.

### Size bounds

The `Encoding` fields are proved with explicit constants:

- `card_le` (no padding): `Nat.card (U x) ≤ 3 * (size x + 1)` (`Spec.card_U_le`). Each part of
  the universe is bounded by the size:
  - `bnd x ≤ size x`;
  - the number of distinct numbers is at most `size x`;
  - the list entries and facts together are at most `size x`.
- `le_card` (no compression): `size x ≤ 18 * (Nat.card (U x) + 1) ^ 3`
  (`Spec.size_le_card`). Every number has `numSize ≤ bnd x + 1`, and every list has length at
  most `bnd x`.

## The problem on structures: `Reads` and `problem`

`Spec.Reads A x` says that the structure `A` represents the instance `x`. It is defined from
the relations of `A` only:

- `rank i` is `Nat.card` of the indices before `i`.
- `NumIs n m`: the element `n` is a number whose bits, read at the ranks of the indices, are
  those of `m`.
- `ListIs R l`: every pair `R i n` has `i` an index with `l[rank i]? = some m` and
  `NumIs n m`, and every position below `l.length` is filled.
- `AtomIs a α`: `a` has a relation symbol, every relation symbol of `a` reads `α.rel`, and
  `arg a` reads `α.args`.
- `ExIs e d`: the facts of `e` read exactly the `Finset` `d.facts`, and `tup e` reads
  `d.tuple`.
- `BodyIs S body`: every element of `S` reads an atom, and each atom occurs in `body` as many
  times as it has representatives (`List.count`). `PosIs` is the same for examples.
- `Reads A x` is the conjunction of these readings for `q.head`, `q.body`, `pos`, `q'.head` and
  `q'.body`.

Then

```lean
problem.Holds A := ∃ x, Reads A x ∧ Problem.IsYes x
```

`Reads` is invariant under isomorphism (`Spec.reads_e`), so `problem` is a `DecisionProblem`.
A structure represents at most one instance up to reordering of the bodies and of the examples
(`Spec.reads_similar`), and `IsYes` does not depend on that order (`Spec.isYes_similar`). So
`problem A` holds iff `IsYes x` for any `x` that `A` reads (`Spec.problem_iff_of_reads`).

`problem` is defined through the concrete `Problem.IsYes` and not by a separate semantics on
structures. The reason is that `IsYes` quantifies over all CQs `q''` and over all data
examples, in containment and in `⪯^cod`. These objects lie outside the structure, so any
semantics on structures would quantify over the same concrete objects. Reading the structure
as an instance states this directly.

Structures that are not well-formed may still read some instance; `problem` treats them in the
same way. The result is stated for `wellFormed ⊓ problem`.

## Well-formedness

`Spec.WFProp A` is a conjunction of 29 clauses. `Spec.wfSentence` is the conjunction of the
same 29 clauses written as first-order sentences in the library's `fo%` syntax, in the same
order. `Spec.realize_wfSentence : A ⊨ wfSentence ↔ WFProp A`. The clauses are:

1. **Sorts.** Every element has exactly one of the six sorts (2 clauses).
2. **Order.** `lt` relates indices only, is irreflexive and transitive, and is total on the
   indices (4 clauses).
3. **Bits.** `bit` relates numbers to indices. Two numbers with the same bits are equal
   (2 clauses).
4. **Relation symbols.** `rel` relates atoms and facts to numbers. It is functional, and every
   atom and fact has a relation symbol (3 clauses).
5. **Lists.** Each of `qhead`, `chead`, `arg a`, `tup e` relates indices to numbers (with `a`
   an atom or fact, `e` an example). It is functional, and the positions it uses are
   downward closed in `lt` (3 clauses each, 12 in all).
6. **Facts.** `factOf` relates facts to examples. Every fact belongs to exactly one example.
   Two facts of the same example with the same relation symbol and the same arguments are
   equal (4 clauses).
7. **No unused elements.** Every number occurs somewhere (as a relation symbol, in a head, as
   an argument, or in a tuple). Every index is at most a position in use: a set bit of a
   number or a filled list position (2 clauses).

What is proved:

- Every encoding satisfies it (`Spec.wf_enc`).
- The decoder succeeds on every structure that satisfies it (`decoding.total`).

Decoding uses only some of the clauses: groups 2, 4 and 5, and the first clause of group 6.
The other clauses exclude junk: overlapping sorts, stray bits, duplicated numbers, facts
outside exactly one example, duplicated facts, and unused elements. The intent
is that the nonempty finite models of `wfSentence` are exactly the structures isomorphic to
encodings. **That converse is not proved in Lean.** Only the two facts above are proved.

Well-formedness is about *representing* an instance. It does **not** include the input
conditions of `Problem.WellFormed`: safety, equal arities, and one arity per relation symbol.
Those conditions are part of `Problem.IsYes`. A concrete input that violates them is still an
instance: it is encoded like any other, its encoding is well-formed, and it is a no-instance
of `problem`.

The empty instance (`q`, `q'` with empty head and body, no example) has an empty universe. The
empty structure is well-formed, reads the empty instance, and is a yes-instance, as the empty
instance is.

## Faithfulness

`Spec.faithful` proves `IsYes x ↔ wellFormed (U x) ∧ problem (U x)`. It combines three facts:

- the encoding of `x` reads `x` (`Spec.reads_enc`);
- the encoding is well-formed (`Spec.wf_enc`);
- `Spec.problem_iff_of_reads`.

## The decoder

`Spec.decode : FinPresentation L → Option Problem.Instance` is a plain computable `def`. It
works as follows:

1. It decides `WFProp` on the presented structure by enumeration (`decide`; `Spec.decWF`) and
   returns `none` when it fails.
2. Otherwise it reads the instance `Spec.dInst S`:
   - the rank of an index is the number of indices before it;
   - the value of a number is assembled from its bits (`ofBits`);
   - a list is read position by position, its length being the number of positions in use;
   - an atom is read as its relation symbol and its argument list;
   - an example is read as the `Finset` image of its facts and its tuple;
   - the bodies and the list of examples follow the order of the elements in the presentation.

`Spec.decoding` bundles it:

- `sound`: on a well-formed presentation, `Reads` holds for the decoded instance
  (`Spec.reads_dInst`), so `IsYes` of it agrees with `problem`;
- `total`: `wellFormed` gives `WFProp` through `realize_wfSentence`.

The `#guard`s at the end of `Spec.lean` check three things:

- the encoder on `x0`;
- that the decoder returns exactly `x0` from a presentation of its encoding;
- that it returns exactly `x1` from a presentation of its encoding whose elements are in a
  shuffled order, and `none` when the order on the indices is removed.

## Other choices

- **One shared index sort.** Bit positions and list positions are the same index elements. So
  `bnd x` is the larger of the bit lengths and the list lengths, and a single linear order
  serves both.
- **`Nat.size` and not `numSize` for the number of bit positions.** The number `0` needs no bit
  position. This makes the "every index is at most a position in use" clause hold exactly.
  `Problem.size` still counts `numSize 0 = 1`, which the size bounds account for.
- **Encoding universe as nested sums.** `U x` is a nested `Sum` type. Its `DecidableEq` instance
  is assembled explicitly, because instance search exceeds its default size limit on the nested
  sum. For the same reason the decidability instance of `WFProp` is synthesized with a raised
  `synthInstance.maxSize`.
