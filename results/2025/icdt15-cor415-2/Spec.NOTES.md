# Notes on `Spec.lean`

`Spec.lean` restates the decision problems of `Problem.lean` over finite relational
structures, using the DescriptiveComplexity library. These are ⪯^cod-specialization-verification
with at most `N` input examples, from Corollary 4.15, item 2, of the published paper.
`MainStatement` says that for some bound `N`, the restriction of the problem to well-formed
structures is DP-hard:

```lean
def MainStatement : Prop :=
  ∃ q, DescriptiveComplexity.DP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

`MainStatement` is stated, not proved, and nothing assumes it. Everything else is proved without
`sorry` and depends only on `propext`, `Classical.choice` and `Quot.sound`. `scripts/check.sh`
prints `CHECK PASSED`.

## Overview of the encoding

An instance `(q, E⁺, E⁻, q')` is first turned into a finite ordered labelled tree (`Spec.T`,
built by `Spec.toTree`). The encoded structure has one element per node of that tree.

| node kind | children, in order |
|---|---|
| `root` (one) | the query node, then the positive examples, then the negative examples, then the candidate node |
| `qry`, `cand` (a CQ) | one `num` node per answer variable (in tuple order), then one `atom` node per body atom (in list order) |
| `pos`, `neg` (a data example) | one `num` node per value of its tuple (in tuple order), then one `atom` node per fact (in list order) |
| `atom` (an atom or a fact) | one `num` node for the relation name, then one `num` node per argument (in order) |
| `num` (one occurrence of a number) | its binary digits (`bit` nodes), least significant first |
| `bit` | none |

The vocabulary `Spec.Lang` is the same for every bound `N`: `Spec.L N := Spec.Lang`. It has:

* `kind k` (unary, one symbol for each of the 8 kinds): the node has kind `k`;
* `one` (unary): the digit is `1`;
* `child x p` (binary): `x` is a child of `p`;
* `lt x y` (binary): `x` and `y` are children of the same node and `x` comes first. It relates
  siblings only; no order is put across different parents.

The bound `N` is the fixed part of the input, not part of the instance. It does not appear in
the structure, and `Spec.problem N` depends on it only through `Problem.IsYes N`.

Concretely, the universe of the encoding of `x` is `Spec.U (toTree x)`, the set of *reversed
addresses* of the nodes of the tree. The root is `[]`, and `i :: p` is the `i`-th child of the
node `p`. The relations are computed by `Spec.treeRel` from the tree. The encoder
(`Encoding.relBool`, i.e. `Spec.encRel`) and the decoder (`Spec.decode`) are plain computable
`def`s; `scripts/CheckSpec.lean` compiles both.

## Numbers: binary, not unary

The instance contains three sorts of numbers: relation names, variables and values. `Problem.size`
counts each occurrence of each of them by its binary length `numSize n = max 1 (Nat.size n)`.

* **A unary encoding is not possible.** Writing `n` as a marked set of `n` elements would make
  the universe exponential in the size. For example, a single fact `R(2^k)` has size `O(k)`.
  That breaks the `card_le` bound of `Encoding`.
* **Capping does not apply.** None of these numbers can be replaced by `min n B` without changing
  the answer. They matter only through equality, but that equality pattern is everything:
  - which body atoms share variables;
  - which facts share values;
  - which symbols are the same relation.

  Capping merges distinct numbers above `B`, which changes the answer in general.
* **The arity needs no encoding.** It is the number of argument children of an atom node, and the
  length of a tuple is the number of its `num` children. No other number occurs in an instance.

So every occurrence of a number is written in binary. It gets its own `num` node, whose children
are its `numSize n` digits:

* the digits are `Nat.bits n`, least significant first, with no leading zero;
* the number `0` is the single digit `0` (`Spec.bitsOf`).

A structure therefore carries the actual numbers, not only their equality pattern.

## Size

Let `x` be an instance. The tree of `x` has:

* one node per delimiter counted by `Problem.size`: the two CQs, each example, and each atom or
  fact;
* one node per digit, which is exactly `Σ numSize`;
* one `num` node per occurrence of a number;
* one `root` node.

So `#universe = size x + (number of occurrences of numbers) + 1`, and since every occurrence
counts at least 1 in `size`, `size x ≤ #universe ≤ 2 · size x + 1` (`Spec.bound_toTree`). Both
`Encoding` bounds are linear (`card_le` with `c = 2`, `le_card` with `c = 1`, degree 1).
`encoding_size` is `rfl`: the declared size is `Problem.size`.

## Lists

All lists of the instance are encoded with their order and their repetitions:

* answer tuples, atom arguments and example tuples, where both order and repetition matter;
* CQ bodies, the facts of examples, and `E⁺`, `E⁻`, where `Problem` uses list membership, but
  repetitions are counted by `Problem.size` and, for examples, by the bound `N`.

Every entry is its own node, and the order of siblings is `lt`. The structure therefore
determines the instance exactly (see "Decoding"), and no instance is compressed.

## The problem on structures

`Spec.problem N` holds on a structure `A` (`Spec.Holds`) when some element `a` and some tree `t`
satisfy all of:

* `ReadTree a t`: reading `A` downward from `a` gives `t`. Each node has exactly the kind and
  bit of `t`, and its children, in the order `lt`, read as the children of `t`;
* `t` has kind `root`;
* the instance read from `t` (`Spec.ofTree`) satisfies `Problem.IsYes N`.

So the yes-instances are defined by the concrete semantics of `Problem`, read off the structure.
Two facts make this sound:

* the tree read at an element is unique (`ReadTree.unique`);
* an isomorphism carries readings along (`ReadTree.map`), which makes the predicate
  isomorphism-invariant.

`Spec.ofTree` is total and lenient. It takes the first `qry` and `cand` children, the `pos` and
`neg` children in order, and ignores children of unexpected kinds. On well-formed structures
the tree is exactly the tree of an instance, so this leniency is never used there. On structures
that are not well-formed, `problem` is whatever this reading gives; `wellFormed ⊓ problem`
excludes them.

## Well-formedness

`wfSentence N` is a first-order sentence: the conjunction of 14 clauses `wfKindEx`, …, `wfMsb`.
They are written with the library's `fo%` syntax. `realize_wfSentence'` proves that the sentence
holds exactly when the structure satisfies `Spec.WF`:

1. every element has exactly one kind; only digits are marked `one`;
2. the kind of every child is allowed by the kind of its parent (`Spec.Allowed`):
   * `root → qry, cand, pos, neg`;
   * `qry, cand, pos, neg → num, atom`;
   * `atom → num`;
   * `num → bit`;
   * so `root` is never a child and `bit` never has children;
3. every non-root element has a parent, and at most one;
4. there is exactly one `root`, one `qry` and one `cand` element;
5. `lt` only relates siblings, and is a strict total order on the children of every node;
6. siblings appear in the order of the ranks of their kinds (`Spec.rank`):
   * among the children of the root, the query comes first, then the positive examples, then
     the negative examples, then the candidate;
   * among the children of a CQ or an example, numbers come before atoms;
7. every atom has at least one child, its relation name; every number has at least one digit;
8. no leading zero: if a number has two or more digits, its last digit in the order `lt` is `1`.

**What Lean proves.**

* Every encoded structure satisfies `WF` (`wf_U`, from `good_toTree`), which is needed for
  `faithful`.
* Every finite, nonempty structure satisfying `WF` decodes to an instance with the same answer
  (`decoding`).

**Argued, not machine-checked.** The conditions are meant to cut out exactly the structures
isomorphic to an encoding. The informal argument:

* Kinds strictly decrease along `child` (`Spec.lev`), and there are unique parents and a unique
  root, so the structure is a tree rooted at the `root` element.
* Item 6 and item 4 fix the shape of the children of the root and of each CQ or example.
* Items 7 and 8 make every list of digits canonical, i.e. equal to `bitsOf` of its value.

The tree read from the structure is therefore `toTree` of the decoded instance. Only the two
directions in the previous paragraph are proved in Lean, not this exactness.

## Decoding

`Spec.decode` takes a presented structure (`FinPresentation`) and works as follows:

* it decides `WF` by brute force over the finite universe (`decWF`), and returns `none` when the
  structure is not well-formed;
* otherwise it finds the root;
* it reads the tree below the root to depth 5 (`dRead5`, the height of the tree of an
  instance);
* it returns `ofTree` of that tree.

The children of a node are listed in the order `lt`: they are sorted by their number of
smaller siblings (`dRank`, `dKids`). Under `WF` that number is injective and monotone, so the
sorted list is the `lt` order (`dKids_order`).

Soundness (`decode_sound`) holds because, under `WF`:

* the root is unique;
* the tree read from it is the unique reading (`dRead5_eq`, `dRead_spec`, `ReadTree.unique`);
* so `problem` holds exactly when the decoded instance is a yes-instance.

Totality (`decode_total`) holds because the root exists under `WF`.

## Other choices

* **One root element.** The root carries no data. It is one extra element, and it makes the
  whole instance a single tree read from a single element.
* **One `num` node per occurrence.** Equal numbers are not shared between occurrences. Each
  occurrence is counted separately by `Problem.size`, so this matches the size exactly.
* **Bit order.** Digits are least significant first. With the order `lt`, the "leading" digit
  is the `lt`-last one.
* **`Problem.Param` is not a vocabulary parameter.** All `L N` are the same vocabulary, as the
  bound is a parameter of the problem and not data of the instance.

## Changes from the previous statement

The previous statement was rejected by the lint of the decoder, with a single flag:
`Spec.dRead` used the result of its recursive call under `List.map`. The tree below the root
was read by a recursion on a depth `f`, started at `f = 5`.

* **What changed.** The decoder no longer recurses. The tree of an instance has height 5
  (root, CQ or example, atom, number, digit). So the reading is now written as six
  non-recursive definitions, `dRead0`, …, `dRead5`. Each one labels the node and maps the
  previous level over the children of the node, listed in the order `lt` (`dKids`).
  `Spec.decode` reads the root with `dRead5`.
* **Proofs.** The recursive `dRead` is kept, for proofs only: `dRead5_eq` shows that
  `dRead5 S x = dRead S 5 x`, and the proofs of soundness and totality are otherwise
  unchanged.
* **What did not change.** The vocabulary `Spec.L`, the problem on structures `Spec.problem`,
  the sentence `Spec.wfSentence`, the encoding, and the decoded instance on every structure are
  all unchanged. No `Coding.Budget` recursion and no `Spec.Bound` certificate were needed.
* **The lint now.** The decoder side has no flags. The lint still reports two flags on the
  encoder side: the recursions `Spec.T.addrs` and `Spec.T.getR` that build the universe and the
  relations of the encoded tree. They are not checked here. The statement is a hardness
  statement, so only the decoder is linted (`scripts/lint-sides` is `dec`).
