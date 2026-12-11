# Notes on `Spec.lean`

The statement is Proposition 18, item 3, for testability: deciding whether an RA expression
(`Problem.Instance`: a database schema, an access schema and an expression) is testable
(`Problem.IsYes`). It is stated as

    def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is neither proved nor assumed. Every other declaration is proved in full, with no
`sorry` and no new axioms. `scripts/check.sh` prints `CHECK PASSED`.

## Overview

An instance is first written as a **finite labelled ordered tree** (`Spec.RT`, built by
`Spec.toRT`). Its encoding is the finite structure whose elements are the nodes of that tree.

| Lean | Role |
|---|---|
| `Spec.Tok` | the 18 node labels |
| `Spec.L` | the vocabulary: `le` (binary), `child` (binary), `lab t` (unary, one per label `t`) |
| `Spec.RT`, `Spec.toRT` | labelled ordered trees, and the serialization of an instance as one |
| `Spec.fromRT` | reads a tree back as an instance (total, with defaults for trees of the wrong shape) |
| `Spec.Rep x t` | the element `x` is the root of the tree `t` (inductive on `t`) |
| `Spec.IsTree` | `le` is a linear order, children come after their parent, each element has exactly one label, and there is exactly one root |
| `Spec.problem` | `IsTree`, and the root represents a tree `t` with `Problem.IsYes (fromRT t)` |
| `Spec.wfSentence`, `Spec.wellFormed` | the first-order grammar of encoded instances (below) |
| `Spec.encoding` | universe = node addresses of `toRT x`, size = `Problem.size` |
| `Spec.faithful` | `IsYes x ↔ (wellFormed ⊓ problem) (encoding of x)` |
| `Spec.decoding` | computable decoder `FinPresentation L → Option Problem.Instance` |

## Vocabulary

* `le x y`: a linear order on all elements. It gives the order of the children of a node, which
  matters for lists, tuples and for the operands of `−`, `×` and `σ`. It also makes acyclicity
  first-order: children come strictly after their parent.
* `child x y`: `y` is a child of `x`.
* `lab t x` for each `t : Tok`: the node `x` has label `t`.

A linear order in the vocabulary is the library's usual convention for encodings that carry
numbers or sequences (for example `binWeights` and `finsat`). The library's hardness notion
(`coRE.Hard`, cofinal hardness under relativized ordered FO reductions `≤ʳᶠᵒ[≤]`) allows reductions
to use an order of the source structure.

## The tree of an instance (`toRT`)

Children are listed in order. `E` stands for any expression label: `db`, `ext`, `const`, `union`,
`diff`, `prod`, `select`, `proj`.

| Node | Children |
|---|---|
| `inst` (the root) | `numList` (the arities of `R₀, R₁, …`), `accList`, `E` (the expression) |
| `accList` | one `entry` per external predicate `L₀, L₁, …` |
| `entry` | `num` (the arity), `patList` |
| `patList` | one `pat` per access pattern listed in `E(L)` |
| `pat` (`I ⇝ O`) | `numList` (`I`), `numList` (`O`) |
| `numList` | `num`, … |
| `num` | its binary digits, `b0`/`b1` leaves, least significant first |
| `db` (`R_r`), `ext` (`L_l`) | `r` (resp. `l`) `tally` leaves, after capping (below) |
| `const` (`α`) | one `num` per value of `α` |
| `union`, `diff`, `prod` | `E`, `E` |
| `select` (`σ_{i=j}`) | `num` (`i`), `num` (`j`), `E` |
| `proj` (`π_s`) | `numList` (`s`, in order, repetitions kept), `E` |

This grammar is `Spec.Tok.shape`, and it is exactly what `wfSentence` checks node by node.

### Numbers: binary, and the one place where unary is possible

None of the numbers of an instance is polynomially bounded in its size `Problem.size`. Arities,
positions (in selections, projections and access patterns) and the values of constant tuples
are counted by their binary length (`Problem.bits`). A unary encoding of them would violate the
`card_le` bound of `Encoding`. So they are written in **binary**: a `num` node with one child per
bit of `Nat.bits n`, least significant first (`0` has no bit child). A `num` node with its bits
takes `1 + Nat.size n` elements, between `bits n` and `2 · bits n`.

**Predicate indices** (`r` in `R_r`, `l` in `L_l`) are capped, then written in **unary**, as the
number of `tally` children of the `db`/`ext` node. The cap is `min r (Problem.size x)`, a bound
polynomial (here linear) in the size of the instance.

* **The answer does not change** (`Spec.isYes_capInst`, proved). There are at most
  `Problem.size x` database predicates and at most `Problem.size x` external predicates. So
  `r` is a valid index exactly when `min r (size x)` is, and if it is valid it is unchanged. An
  out-of-range index makes `Expr.arity` return `none`, and hence the instance a no-instance,
  both before and after capping (`arity_capExpr`, `capExpr_eq_self`).
* **The size bounds hold.** The tally count is at most `size x` per `db`/`ext` node, so the
  universe is at most quadratic in the size. The bound is not the number of predicates (the
  schema length): `bits r` counts in `Problem.size` even for a huge out-of-range `r`, and
  capping at the schema length would compress such an instance below its declared size
  (`le_card` would fail). With the cap at `size x`, either `r ≤ size x` and the `r` tallies
  cover `bits r ≤ r + 1`, or `r > size x ≥ bits r` and the `size x` tallies cover it.

The other numbers cannot be capped without changing the answer. A position or arity matters up
to arbitrarily large values, and constant values are compared with database values.

### Finite sets of positions

`I` and `O` in a pattern are written as the `numList` of their elements in increasing order
(`Finset.sort`). The reader takes `List.toFinset`, so the order and repetitions in a structure
do not matter.

## The encoding (`Spec.encoding`)

* **Universe.** `Univ x` is the set of addresses of the nodes of `toRT x`. An address is the list
  of child indices followed from the root (`Spec.paths`), as a subtype of a `Finset (List ℕ)`.
  Its cardinality is the number of nodes (`card_univ`).
* **Relations** (`relBool`, computable):
  * `le p q` is the lexicographic order of addresses, i.e. the preorder of the tree;
  * `child p q` holds when `q` is `p` followed by one more index;
  * `lab t p` holds when the node at address `p` has label `t`.
* **Size** is `Problem.size` (`encoding_size` is `rfl`).
  * `card_le`: `card ≤ 6 · (size + 1)²` (`toRT_upper`; quadratic because of the tallies).
  * `le_card`: `size ≤ 2 · card` (`toRT_lower`).

## The problem (`Spec.problem`)

`Holds A` says:

1. `IsTree A` holds; and
2. the root `r` (there is exactly one) satisfies `Rep r t` for some tree `t` with
   `Problem.IsYes (fromRT t)`.

`Rep x (node a cs)` says that `x` has label `a`, and that the children of `x`, listed in
increasing `le` order, are pointwise roots of the trees `cs`. It is unique for a given `x`
(`rep_unique`). Isomorphism invariance holds because `Rep` and `IsTree` transport along
isomorphisms (`rep_iso`, `isTree_iso`).

`fromRT` reads the tree back:

* labels select the expression constructors;
* `num` nodes are read as binary (any child not labelled `b1` counts as `0`);
* tally counts become indices.

A subtree of the wrong shape is read with a default (the empty constant tuple, the empty
pattern, and so on). Such trees never satisfy `wfSentence`.

## Well-formedness (`Spec.wfSentence`)

`wfSentence` is a conjunction of first-order sentences. Its meaning is `Spec.WF`
(`realize_wfSentence`, proved):

* `le` is a linear order (`linSentence`);
* `child x y → x < y` (`childLtSentence`), which makes the child relation acyclic;
* every element has exactly one label, and the children of a node with label `t` have the
  shape `Tok.shape t` (`labelSentence`). A shape is one of: no child; any number of children
  with labels in a set; or exactly two or three children, in increasing order, with given label
  sets;
* exactly one element has no parent (`rootSentence`), and it is labelled `inst`
  (`rootInstSentence`);
* every element has at most one parent (`parentSentence`), so the structure is a tree rather
  than a DAG with shared subexpressions.

Every well-formed structure is a tree following the grammar, and so it represents an instance:
the one the decoder reads. Up to isomorphism, the well-formed structures are the encodings
except for a few non-canonical forms, each read as the instance it denotes:

* the order need only put children after their parent and order siblings; it need not be the
  preorder;
* a `num` node may carry extra high-order `b0` digits (leading zeros);
* a `numList` for a set of positions may be unsorted or contain repetitions;
* a `db`/`ext` node may carry more tallies than the cap, which is an uncapped index.

## Faithfulness (`Spec.faithful`)

For every instance `x`:

* the encoded structure satisfies `WF`, hence `wfSentence` (`enc_wf`);
* its root is the address `[]` and represents `toRT x` (`rep_enc`);
* `fromRT (toRT x) = capInst x` (`fromRT_toRT`), and `IsYes (capInst x) ↔ IsYes x`
  (`isYes_capInst`).

## Decoding (`Spec.decoding`)

`Spec.decode` works on a presented structure `S : FinPresentation L`:

* it checks `IsTree (Fin S.card)` by brute force over the finite universe, and returns `none`
  if it fails;
* it takes the root and reads the tree below it with `buildB`. The children of a node are sorted
  by the presented `le` (`List.mergeSort`), and the label of a node is its first label in
  `allToks`;
* it reads the instance written by that tree with `fromRTB`. This is `fromRT`, except that the
  expression is read by `exprOfB`.

The two recursions on trees are written with `Coding.Budget.fix`, and each is run with
`Coding.Budget.run … S.card`, a budget of `S.card` calls:

* `buildB a` (`Fin S.card → Budget RT`): one call per node of the tree it builds. The trees below
  the children are built by `List.mapM` over `childrenOf S a`;
* `exprOfB t` (`RT → Budget Problem.Expr`): the same case analysis as `exprOf`, one call per
  expression node. `∪`, `−` and `×` make two calls.

If a budget runs out, `decode` returns `none`. Both proofs are complete:

* `decode_sound`. Assume `IsTree` holds and the tree reader returns a tree `t` with budget
  `S.card`. Then the root represents `t`, and `nodes t ≤ S.card` (`buildF_sound`: each call
  spends exactly one unit and adds one node). So `exprOfB` has enough budget, and `fromRTB t`
  returns `fromRT t` (`exprF_total`, `fromRTB_run`). Since `Rep` is unique,
  `problem (Fin S.card)` holds exactly when `fromRT t` is a yes-instance (`holds_iff_rep`).
* `decode_total`. On a well-formed structure, the budget `S.card` suffices for `buildB`
  (`buildF_total`). The calls of the tree reader below the root visit the elements of
  `visit S.card r`. This list has no repetition (`visit_nodup`): children come after their
  parent, and every element has at most one parent (`WF`), so the subtrees of distinct
  children are disjoint (`visit_disjoint`). Hence its length is at most `S.card`. The depth
  needs no separate bound, because `above a` decreases along `child`.

The encoder (`encoding.relBool`) is a plain computable definition. On small instances, `decode`
applied to a presentation of `encoding.Univ x` returns `capInst x`, also when the elements of
the presentation are permuted.

### Changes from the previous statement

The previous statement was rejected by the lint of the decoder (`scripts/CodingLint.lean`). The
lint flagged two places:

* `Spec.build`, where the result of the recursive call was used under `List.map`;
* `Spec.exprOf`, which makes two recursive calls on the same path.

The vocabulary `Spec.L`, the problem `Spec.problem` (with `Holds`, `Rep`, `IsTree`, `fromRT`
and `exprOf`), the well-formedness sentence `Spec.wfSentence`, and the encoding are unchanged.
Only the decoder changed:

* the depth-bounded `build` is replaced by `buildB`, a recursion on a budget with
  `List.mapM`;
* the decoder reads expressions with `exprOfB`, a recursion on a budget, and reads instances
  with `fromRTB`, which calls `exprOfB`. `exprOf` and `fromRT` stay unchanged as the
  definitions that `problem` uses, and the proofs show that the budgeted readers compute the
  same values;
* both budgets are `S.card`, a count. No `Spec.Bound` certificate is needed.

The lint now accepts the decoder: it reports `buildB` and `exprOfB` as recursions on a budget,
and `ofBits` as an accepted structural recursion. The encoder still has lint flags (the
recursions of `paths`, `sub`, `exprRT` and `Problem.Expr.size`). For this hardness statement
the check looks only at the decoder (`scripts/lint-sides` is `dec`), so these flags do not
count.

## Other choices

* **Tree, not DAG.** `Problem.Instance` is a tree. Sharing would let a structure denote an
  expression exponentially larger than itself, so `wfSentence` requires at most one parent.
* **Labels on nodes, not distinct sorts.** One unary predicate per label keeps the grammar local:
  each shape constraint mentions a node and its children only. Distinct list labels
  (`numList`, `accList`, `patList`) let each constraint be checked without context.
* **The trivial pattern `[ar(L)] ⇝ ∅`** is not written. `Problem` adds it implicitly
  (`availablePatterns`), and the tree records `E(L)` as listed in the instance.
* **Ill-formed instances are encoded as they are.** Examples are an arity mismatch, a position
  out of range, or a pattern outside `[ar(L)]`. `Problem.IsYes` makes them no-instances, and
  so does `problem` on their encodings, since the decoded instance is the instance itself (up
  to capping).
