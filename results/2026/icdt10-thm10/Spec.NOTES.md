# Notes on `Spec.lean`: Schedulability (Theorem 10) on finite structures

`MainStatement` is

    DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)

that is, Schedulability is NP-complete on the well-formed structures of the vocabulary
`Spec.L`. It connects to `Problem.IsYes` in two ways:
- `Spec.faithful`: for every concrete instance `I`, `Problem.IsYes I` holds iff the
  encoded structure satisfies both `wellFormed` and `problem`.
- `Spec.decoding`: a computable decoder that reads every well-formed structure back as a
  concrete instance with the same answer.

## Vocabulary `Spec.L`

| symbol | arity | meaning on an encoded instance |
|---|---|---|
| `txn` | 1 | the element is a transaction |
| `op` | 1 | the element is an operation |
| `pos` | 1 | the element is a bit position of object names |
| `bound` | 1 | the element is in the marked set whose cardinality is the (capped) bound `k` |
| `inTxn o t` | 2 | operation `o` belongs to transaction `t` |
| `prec o o'` | 2 | `o` comes strictly before `o'` in their common transaction |
| `write o` | 1 | `o` is a write. Unmarked operations are reads |
| `bit o b` | 2 | bit `b` of the name of the object of `o` is `1` |

## The encoding (`Spec.encoding`)

For an instance `I = (T, k)`, the universe `Spec.Univ I` is the disjoint sum
`Fin |T| ⊕ Fin N ⊕ Fin w ⊕ Fin (min k (size I))`:

- **Transactions:** one element per transaction. Element `i` is the `i`-th transaction of
  the list, which is its id in `Problem.lean`.
- **Operations:** one element per operation. They are indexed by `Problem.ops T`, the list
  of positions `(i, j)`, and `N` is its length. The operation at `(i, j)` gets:
  - `inTxn` to transaction element `i`;
  - `prec` to every operation `(i, j')` with `j < j'`;
  - `write` if its type is `W`.

  `prec` is the full strict order inside a transaction, not the successor relation. This
  lets well-formedness say in first-order logic that it is a strict total order on each
  transaction.
- **Object names, in binary:** there are `w = width T` bit-position elements, where `w` is
  the largest `bitLength` of an object name occurring in `T` (0 if there are no
  operations). `bit (op p) (pos b)` holds iff bit `b` of the object name of `p` is 1.
  Every name in `T` is `< 2^w`, so two operations are on the same object exactly when
  they have the same set of bits (`eq_iff_testBit`). The positions carry no order
  relation, because object names are only ever compared for equality.
- **The bound `k`, in unary:** it is the cardinality of the marked set `bound`, after
  capping `k` to `cap I = min k (size I)`.

### Why object names are in binary and `k` is in unary

`Problem.size` counts `bitLength` for every object name and for `k`. The library's
`Encoding` requires polynomial bounds both ways between `size` and the cardinality of
the universe.

- **Object names cannot be written in unary.** A name `n` would take about `n`
  elements, which is exponential in its `bitLength`, so `card_le` fails.
- **Object names cannot be capped.** Capping replaces `n` by `min n c` and merges
  distinct objects, which changes the answer.
- **Objects cannot be bare elements.** Representing an object as just an element with no
  name breaks `le_card`: `size` grows with the bit lengths of the names while the
  universe does not.

So names are written in binary, over shared bit positions.

- **`k` is written in unary after capping.** Capping does not change the answer:
  `Frame.holds_cap` proves that a schedule witnessing span `≤ k` can be compressed (each
  time replaced by its rank among the times used) to one with span at most the number of
  operations, and `N ≤ size I`.
- **Why the cap is `size I` and not `N`:** with the cap `N`, a huge `k` (large
  `bitLength k`) on a tiny transaction set would break `le_card`. With the cap `size I`,
  the marked set has at least `bitLength k - 1` elements.

### Size bounds (proved at construction)

- `card (Univ I) = |T| + N + w + min k (size I) ≤ 4 (size I + 1)` (`univ_le_size`).
- `size I = bitLength k + |T| + N + Σ bitLength(obj) ≤ (card + 1)^2` (`size_le_univ`),
  using `Σ bitLength(obj) ≤ N · w` and `bitLength k ≤ cap I + 1`.

`encoding.size` is `Problem.size` by definition (`encoding_size := rfl`). The encoder
`encRel` is a plain computable `def`, and so are `width`, `cap` and `Univ`.

## The problem on structures (`Spec.problem`)

`Spec.Frame` bundles what Schedulability is about: the operations, "same transaction",
the in-transaction order, "is a write", "same object", and a bound. `Frame.Holds`
restates `Problem.IsYes` clause by clause:
- the read/write-at-most-once condition;
- a schedule (`IsSched`) that is conflict equivalent (`ConflictEquiv`, through
  `Depends`) to some serial schedule (`IsSerial`: no concurrent operations,
  non-interleaving);
- every operation finishing by the bound: `s x + 1 ≤ bound`, which is the paper's
  `span(s) ≤ k`.

`isYes_iff` proves `Problem.IsYes I ↔ (concFrame I).Holds`, where `concFrame I` is the
frame over operation positions.

On a structure `M`, `structFrame M` reads off:
- the operations: elements satisfying `op`;
- same transaction: `SameTxn x y`, i.e. both are `inTxn`-related to a common element;
- the order: `prec`;
- writes: `write`;
- same object: `SameObj x y`, i.e. `x` and `y` have the same `bit`-successors;
- the bound: `Nat.card` of the `bound` set.

`problem M` is `(structFrame M).Holds`. Schedules are arbitrary functions `M → ℕ`; only
their values on operations matter. Isomorphism invariance is `holds_of_iso`.

**The read/write-at-most-once condition is in `problem`, not in well-formedness.**
`Problem.IsYes` puts this standing assumption (`Problem.WellFormed`) inside the yes
condition. Instances that violate it are still instances (no-instances), so their
encodings must be well-formed and rejected by `problem`. On structures it reads: two
different operations attached to a common transaction, either both writes or both not
writes, never have the same bits.

## Well-formedness (`Spec.wfSentence`, `Spec.WF`)

`wfSentence` is a first-order sentence. `realize_wfSentence` proves it equivalent to
`Spec.WF`, which says:

1. every element is of exactly one sort among `txn`, `op`, `pos`, `bound`;
2. `inTxn` only relates operations to transactions;
3. every operation is attached to exactly one transaction;
4. `prec` only relates two operations attached to a common transaction;
5. `prec` is irreflexive and transitive, and total on distinct operations of a common
   transaction;
6. only operations are writes;
7. `bit` only relates operations to positions.

All of this holds on encoded instances (`wf_enc`). The well-formed structures are not
exactly the isomorphic copies of encodings, and nothing beyond what decoding needs is
imposed. In particular, well-formedness does **not** require:
- that some operation sets the highest bit position;
- that the bound set has at most `size` elements;
- an order on the positions.

Such structures still decode to concrete instances with the same answer, so they are
not junk.

## The decoding (`Spec.decoding`)

`Spec.dec S` returns `none` unless `WF` holds; this is decided by `decWF`, a computable
`Decidable` instance. On a well-formed presentation it returns `decodeInst S`:

- **Transactions:** the `txn` elements in increasing order (`txList`).
- **Operations of transaction `t`:** its operations sorted by their number of
  `prec`-predecessors (`opsOf`, using `List.mergeSort`).
- **Each operation:** its type is `W` iff `write`. Its object name is the index of the
  least element with the same bit set (`objName`). The bit set is not read as a binary
  number, since only equality of objects matters. The decoded names therefore generally
  differ from the encoded ones, but they define the same "same object" relation.
- **`k`:** the cardinality of the `bound` set, with no cap.

Soundness (`holds_decode`) uses the index equivalence `decIndex`. It identifies the
positions of the decoded instance with the operation elements and preserves every
frame predicate. Totality is immediate from the `if` on `WF`.

The decoder was run on the encoding of Example 2 of the paper. It recovers the same
transactions with the objects renamed, and `k = 3`. A structure with an operation that
belongs to no transaction decodes to `none`.

## Proof organization

- `Frame.holds_iff_of_index` transports `Frame.Holds` along a bijection between the
  operations of two frames that preserves every predicate.
- Faithfulness (`faithful`) is the chain:
  - `isYes_iff`;
  - capping the bound (`Frame.holds_cap`, with `ops T` as the list of operations);
  - `holds_enc`, with the index equivalences `posIndex` and `opIndex`;
  - `wf_enc`.
- The decoding's soundness is `isYes_iff` together with `holds_decode`.

`MainStatement` is stated, not proved or assumed. Everything else is proved, using only
the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `scripts/check.sh`
prints `CHECK PASSED`.
