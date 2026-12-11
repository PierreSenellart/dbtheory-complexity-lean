# Notes on `Spec.lean`

Statement, with the DescriptiveComplexity library, of Proposition 7 of Neider, Sabellek,
Schmidt, Vehlken, Zeume, *Learning Tree Pattern Transformations*: the decision version of
LearningTreeTransformations is NP-hard with `s = 3`, `r = 2` and binary example trees.
The concrete problem (`Problem.Instance`, `Problem.size`, `Problem.IsYes`) is the one of
`Problem.lean`; `s`, `r` and the binary restriction are already fixed there.

```lean
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
```

## Changes from the previous statement

The previous statement was rejected by the linter of the encoder and the decoder
(`scripts/CodingLint.lean`) for one flag on the decoder: the recursion of `readTree`, a
structural recursion on a depth bound, used the results of its recursive calls under
`List.map`. Only that function changed:

* `readTree` is now a recursion on a budget (`readTreeB`, with `Coding.Budget.fix`), started
  with a budget of `S.card`, the number of elements of the presentation (see "The
  decoding" below). It no longer takes a depth argument. `Spec.lean` imports `Coding`.
* The proof that the decoder reads the right trees now also proves that the budget
  suffices on well-formed structures (`readAux`, `treeAt_readTree`, with the auxiliary
  `readStep` and `below`).

The vocabulary `L`, the problem `problem`, the well-formedness condition `WF`,
`wfSentence` and `wellFormed`, and the encoding are unchanged. The linter has no flag on
the decoder, which is the side that a hardness statement needs (`scripts/lint-sides` is
`dec`). It still flags the encoder (the mutual recursion `treeElems`/`forestElems` and the
recursion `sub`), but the check does not use the encoder side for this statement.

## Status

`MainStatement` is stated, not proved and not assumed. Everything else (`encoding_size`,
`faithful`, `decoding`, and the lemmas they use) is proved, with no `sorry` and no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. `scripts/check.sh` prints `CHECK PASSED`.

## Vocabulary `Spec.L`

Declared with the library's `fo_language`. There are eleven relation symbols (prefix `tt`):

| symbol | arity | meaning in an encoded instance |
|---|---|---|
| `pair` | 1 | the element is an example pair |
| `node` | 1 | the element is a node of an example tree |
| `bit` | 1 | the element is a binary digit of the label of a node |
| `src p r` | 2 | `r` is the root of the source tree `tᵢ` of the pair `p` |
| `tgt p r` | 2 | `r` is the root of the target tree `t⋆ᵢ` of the pair `p` |
| `anc u v` | 2 | `u` is a strict ancestor of `v` (in the same tree) |
| `child u v` | 2 | `v` is a child of `u` |
| `sib v w` | 2 | `v`, `w` are children of the same node and `v` comes before `w` |
| `bitOf v b` | 2 | `b` is a digit of the label of the node `v` |
| `bitLt b c` | 2 | `b`, `c` are digits of the same label and `b` is less significant |
| `one b` | 1 | the digit `b` is `1` |

`IsPair`, `Src`, `Anc`, … (abbreviations) read these symbols off a structure.

## The encoding (`Spec.encoding`)

The universe of the encoding of an instance `I = [(t₀, t⋆₀), …]` consists of:

* one **pair element** per example pair (`Elem.pair i`, for the `i`-th pair of the list);
* one **node element** per node of `tᵢ` and per node of `t⋆ᵢ` (`Elem.node i s p`, where
  `s = false` for the source tree and `s = true` for the target tree, and `p` is the
  node's address: the list of child indices from the node up to the root, so the `k`-th
  child of the node at address `p` is at address `k :: p`, and the root is at `[]`);
* one **digit element** per binary digit of the label of each node (`Elem.bit i s p j`,
  the digit of weight `2 ^ j`, for `j < Problem.bitLength a`).

The relations are computed by `Bool`-valued functions (`ePair`, `eSrc`, `eAnc`, `eChild`,
`eSib`, `eBitOf`, `eBitLt`, `eOne`, …) and `encRel`:

* `src`/`tgt` link pair `i` to the node at address `[]` of side `false`/`true`;
* `anc` relates two nodes of the same tree when the address of the first is a strict
  suffix of the address of the second; `child` relates the node at `p` to the nodes at
  `k :: p`; `sib` relates `k :: p` to `k' :: p` when `k < k'`;
* `bitOf` relates the node at `p` to its digits, `bitLt` orders the digits of a node by
  weight, `one` marks digit `j` of a node with label `a` when `a.testBit j`.

The universe is the subtype of `Elem` given by the duplicate-free list `elems I`
(`elemsFinset I`), so it has computable `DecidableEq` and `Fintype` instances.

**Size.** `card_univ` shows that the universe has exactly `Problem.size I` elements: per pair,
one pair element plus, per node of both trees, one node element and `bitLength a`
digit elements. Both size bounds of `Encoding` are therefore linear (`c = 1`, `d = 1`),
and `encoding_size : encoding.size = Problem.size` holds by definition.

### Numbers

The only numbers in an instance are the node labels (`Σ = ℕ`); `s = 3` and `r = 2` are
fixed and not part of the input. A label is written **in binary**, as its digit elements,
not in unary:

* a unary label (a marked set of `a` elements) is not allowed by the size bounds: the size
  counts `bitLength a = ⌊log₂ a⌋ + 1` for a label `a`, so `card_le` would fail;
* capping a label (replacing it by its minimum with a polynomial bound) would change the
  answer, since distinct labels would be merged and labels are compared for equality by
  matches (a pattern can also contain a specific label of `Σ`). So capping is not used.

A label `a` has exactly `bitLength a` digits, without leading zeros: `0` is written with one
digit `0`. Labels are the only numbers, so there is no unary encoding anywhere.

`Encoding.relBool` is the plain `def` `encRel`. The encoder is computable. It was run on a
small two-pair instance: the universe had `Problem.size I = 35` elements, and `decode`
applied to the presentation of the encoded structure returned the original instance
(so the decision procedure for `Spec.WF` returned `true`).

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence (written with the library's `fo%` syntax): a
conjunction of 25 clauses. `realize_wfSentence` proves that it holds exactly when the
structure satisfies `Spec.WF`, whose fields are:

1. every element is exactly one of a pair, a node, or a digit;
2. `src`/`tgt` relate a pair to a node that has no ancestor (a root);
3. every pair has exactly one `src` root and exactly one `tgt` root;
4. every root node is the `src` or `tgt` root of some pair, and of exactly one pair in
   exactly one role (no root is shared);
5. `anc` relates nodes only, and is irreflexive and transitive. The ancestors of a node
   are totally ordered by `anc`;
6. `child` is exactly the covering relation of `anc`;
7. `sib` relates children of a common node only, is irreflexive and transitive, and
   totally orders the children of each node;
8. `bitOf` relates nodes to digits; every digit belongs to exactly one node; every node has
   at least one digit;
9. `bitLt` relates digits of a common node only, is irreflexive and transitive, and
   totally orders the digits of each node;
10. `one` holds only of digits; the most significant digit of a node is `1` unless it is
    the node's only digit (no leading zeros).

Choices:

* **`anc` is part of the vocabulary.** With `child` alone, being a forest (acyclic, every node
  reaching a root) is not first-order. With `anc` among the relations it is: in a finite
  strict order in which the ancestors of every node form a chain, the covering relation is
  a forest, and every node has a minimal ancestor, which is a root. Clause 4 attaches that
  root to exactly one pair and side. The encoder computes `anc` directly (address suffixes).
* **Tight conditions.** These conditions describe exactly the encodings of instances, up to
  isomorphism and up to the order of the pairs. Junk elements, orphan nodes, shared
  roots, nodes without digits, and leading zeros are all excluded.
* **The binary-tree restriction is not part of well-formedness.** As in `Problem.lean`
  (`Problem.NOTES.md`, item 1), an instance with a non-binary example tree is well-formed
  and is a no-instance. The restriction lives in `Problem.IsYes`, and so in `Spec.problem`.

`wellFormed` is `DecisionProblem.ofSentence wfSentence`, as required.

## The problem on structures (`Spec.problem`)

On a structure `A`:

* `TreeAt v t`: the subtree rooted at the element `v` is `t`. The label of `v` is the
  number whose binary digits, least significant first, are the `bitOf`-digits of `v`
  sorted by `bitLt` (`LabelIs`, `BitsValue`). The `child`-children of `v`, sorted by `sib`
  (`Enumerates`), carry the subtrees of the root of `t`, in order.
* `PairIs p q`: the pair element `p` has a `src` root carrying `q.1` and a `tgt` root
  carrying `q.2`.
* `Represents A I`: every pair of `I` is carried by some pair element, and every pair
  element carries some pair of `I`.

`problem A := ∃ I, Represents A I ∧ Problem.IsYes I`. It is invariant under isomorphism
(`represents_iso`). On a well-formed structure, every node carries exactly one tree and every
pair element exactly one pair of trees (`treeAt_unique`, `pairIs_unique`). So the instances
it represents all have the same set of pairs, and `Problem.IsYes` depends only on that set
(`isYes_congr`). Hence `problem A` holds exactly when *the* instance read off `A` is a
yes-instance (`problem_iff`). The order and repetitions of the pairs of an instance are
not represented: one pair element per list entry is encoded, but two equal entries carry
the same pair, which does not change `Problem.IsYes`. On structures that are not
well-formed, `problem` is some isomorphism-invariant property; only `wellFormed ⊓ problem`
is used.

**Faithfulness** (`Spec.faithful`): `wf_encoding` shows that every encoded structure
satisfies `WF`, and `represents_enc` that it represents its instance. Together with
`problem_iff`, this gives `Problem.IsYes I ↔ (wellFormed ⊓ problem) (encoding.Univ I)`.

## The decoding (`Spec.decoding`)

`decode : FinPresentation Spec.L → Option Problem.Instance` is a plain computable function:

1. it decides `WF (Fin S.card)` by brute force over the finite universe (`decidableWF`; the
   quantifiers have depth at most 3) and returns `none` if the check fails;
2. otherwise, it lists the pair elements in increasing order. For each pair element, it finds
   its `src` and `tgt` roots (`srcOf`, `tgtOf`), and reads the tree rooted at each
   (`readTree`). Children are sorted by their rank for `sib`, and digits by their rank for
   `bitLt` (`sortBy`, a merge sort on ranks). A label is the value of its sorted digits
   (`digitsValue`).

**Reading a tree on a budget.** `readTreeB` is a recursion written with
`Coding.Budget.fix`: at a node `v` it reads the trees of the children of `v` one after the
other (`List.mapM rec (childrenOf S v)`) and returns the node with label `labelOf S v`
and these subtrees. Every node read spends one unit of the budget. `readTree S v` runs it
with `Coding.Budget.run (readTreeB S v) S.card`, a budget of `S.card` units (the number of
elements of the structure, a count for the linter). If the budget did not suffice, it
would return the leaf labelled `0` (`Option.getD`).

On a well-formed structure the budget suffices, and this is proved (`readAux`,
`treeAt_readTree`). The nodes of the subtree of `v` (`below S v`: `v` and the `anc`-
descendants of `v`) number at most `S.card`. The subtrees of distinct children of a node
are disjoint (by `anc_total` and the fact that `child` is the covering relation of
`anc`), and they lie strictly below the node. So reading the subtree of `v` spends at
most `(below S v).card` units, and the tree that is read is the one rooted at `v`
(`TreeAt v t`).

`decode_sound`: if `decode S = some I`, then `S` is well-formed and represents `I`, so
`Problem.IsYes I ↔ problem (Fin S.card)`. `decode_total`: every well-formed presentation is
decoded. On a well-formed structure, the size of the decoded instance is the number of
elements of the structure (an observation about the definitions, not a proved lemma).

## Other remarks

* The empty instance is encoded by the empty structure. It is a yes-instance (`Γ = []`), and
  the empty structure is well-formed and a yes-instance of `problem`.
* `Spec.encoding` is declared with `abbrev` and `Spec.univStructure` names its structure
  instance, so that the elements of an encoded universe can be destructured in proofs. The
  structure is the one the library derives from `relBool` (`Encoding.str`).
