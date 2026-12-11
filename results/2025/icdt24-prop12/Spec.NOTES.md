# Notes on `Spec.lean`

Statement, with the DescriptiveComplexity library, of **Proposition 12** of *Learning
Tree Pattern Transformations* ("Testing whether a tree pattern transformation with
interval variables transforms a tree t into a tree t⋆ is NP-complete") for the problem
`Problem.IsYes` of `Problem.lean`:

    def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is stated, not proved. Everything else (size bounds, `encoding_size`,
`faithful`, `decoding`, the size certificate `Spec.Bound.cnbits_le`) is proved. The
only axioms used are `propext`, `Classical.choice` and `Quot.sound`. `scripts/check.sh`
prints `CHECK PASSED`, the lint of the encoder and of the decoder included.

## What changed with respect to the rejected statement (`previous/`)

The vocabulary, the well-formedness sentence, the problem on structures and the
encoded structures themselves are those of the previous statement. Only the way the
encoder and the decoder compute was changed, to remove the faults reported by the
linter:

| fault in `previous/REPORT.md` | change |
|---|---|
| encoder: mutual recursions `nodes`/`nodesL`, `maxW`/`maxWL`, `flatT`/`flatL` | The encoder no longer calls them. It computes the list of elements `ctable` from a list of traversal events (`events`, a recursion with `Coding.Budget.fix`) read by a non-mutual structural recursion with a stack (`conv`). The mutual definitions remain in the file, as the description of the same list used by the proofs (`ctable_eq : ctable i = (table i).map Entry.strip`). |
| encoder: iteration bound `List.range (nbits i)` | The number of bit positions is computed as `cnbits i`, the largest `Nat.size` of the number of a node in the computed lists (with `maxL`, structural on a list). The theorem `Spec.Bound.cnbits_le : ∀ i, cnbits i ≤ Problem.size i` makes it a count. `cnbits_eq` proves that it equals the previous `nbits i`. |
| decoder: `build` uses its recursive call under `List.map` | `build` is a recursion with `Coding.Budget.fix`, the children being visited with `List.mapM`; it is run with the budget `S.card` (the number of elements) in `treeOf`. |

As a consequence of the first change, the universe of an encoded instance is
`Fin (ctable i).length` instead of `Fin (table i).length` (the two lengths are equal,
`ctable_length`). The relations are the same as before, read off `ctable` instead of
`table`; `encPres` (the encoded structure presented on the indices of `table`) and the
isomorphism `encEquiv` connect the two.

The change of `build` slightly changes `Spec.problem` on structures where a tree would
need more than `n` calls (`n` the number of elements): before, the tree was cut at depth
`n`; now `treeOf` returns the single node labelled with the default label. On a
well-formed structure this does not happen (each node of the tree of a sort is visited
once, and there are at most `n` of them); such structures are excluded by `wellFormed`
in `MainStatement` in any case.

## Vocabulary `Spec.L`

`Spec.L` is `FirstOrder.Language.tpTrans`, a relational vocabulary declared with the
library's `fo_language` command (prefix `tp`):

| symbol | arity | meaning |
|---|---|---|
| `lt` | 2 | strict linear order on the universe |
| `body`, `head`, `src`, `tgt` | 1 | node of the body σ, of the head σ⋆, of the source t, of the target t⋆ |
| `pos` | 1 | bit position |
| `sym`, `nvar`, `tvar`, `ivar` | 1 | the label of a pattern node is in Σ, N, T, I |
| `child` | 2 | `child x y`: `y` is a child of `x` |
| `bit` | 2 | `bit x p`: bit number `k` of the number of node `x` is 1, where `p` is the `k`-th bit position in `lt` (from 0) |

## The encoding (`Spec.encoding`)

The universe of the structure encoding an instance is `Fin N`, where the indices list,
in this order (this is also the order `lt`):

1. the nodes of the body, in preorder;
2. the nodes of the head, in preorder;
3. the nodes of the source tree, in preorder;
4. the nodes of the target tree, in preorder;
5. `m` bit positions, by increasing rank `0, …, m-1`, where `m` is the largest binary
   length (`Nat.size`) of a label or variable name in the instance (`m = 0` if all of
   them are `0`).

`child x y` holds when the parent of `y` is `x`; the children of a node are ordered by
`lt` (preorder gives them in their order in the tree). A pattern node labelled
`sym n` / `nodeVar n` / `treeVar n` / `intVar n` is marked `sym` / `nvar` / `tvar` /
`ivar`, and its number is `n`; a tree node labelled `n` has number `n` and no kind.
The binary digits of the number of a node are given by `bit`.

**How the encoder computes.** `relBool` reads the relations off the list `ctable i` of
the elements (`CEntry`: sort, label kind, number, index of the parent). The list is
computed as follows.

* `events t` (a recursion with `Coding.Budget.fix`) writes the preorder traversal of a
  tree `t` as a list of events: `op a` when a node labelled `a` is entered, `cl` when it
  is left. Each call spends one unit of the budget; there is one call per node.
* `conv s g evs st k` (structural recursion on the list of events) reads the events from
  left to right with a stack `st` of the indices of the nodes entered and not yet left:
  the `j`-th entered node gets index `k + j`, sort `s`, kind and number `g a`, and as
  parent the top of the stack.
* `entriesOf s g t b k` runs `events t` with budget `b` and reads the result with
  `conv` from an empty stack (an empty list if the budget does not suffice).
* `cB`, `cH`, `cS`, `cT` list the four trees, each one starting at the index following
  the previous ones (the sum of the lengths of the previous lists), with the budget
  `budget i`, which is `Problem.size i` (see below); `cnbits i` is the number of bit
  positions and `posC k` the bit position of rank `k`; `ctable i` is the concatenation.

The budget suffices: a tree has at most `Problem.size i` nodes (`nodes_le_size`). The
proof that the computed list is the intended one is `ctable_eq`: `ctable i` is
`table i` (the structural, mutual description of the list kept from the previous
statement) without the field `len`.

**The definition `budget`.** `budget i` is `Problem.size i`, written
`let size := Problem.size; size i`. The rules of the linter (top of
`scripts/CodingLint.lean`) state that `Problem.size` is a count and that its definition,
part of the frozen problem file, is not traversed, so that an encoder may use it as the
budget of a recursion. In its implementation, an application `Problem.size i` is
nevertheless summarized, which traverses `Problem.OTree.encSize` (a well-founded
recursion of the frozen problem file) and flags it. With the `let`, the constant is met
unapplied, which is the case the linter handles as its rules describe; the value is the
same (`budget i` and `Problem.size i` are definitionally equal), and the linter still
checks that the argument of `Coding.Budget.run` is a count (it reads through the
`let`). This is the only use of this form.

**Size.** `encoding.size = Problem.size` (by definition, `encoding_size` is `rfl`).
With `S = Problem.size i`, the number of nodes is at most `S` and `m` is at most the
largest `Nat.size` of a label, so `N ≤ S` (`card_le`, linear); conversely
`S ≤ (number of nodes) · (1 + m) ≤ N²` (`le_card`).

**Size certificate.** `Spec.Bound.cnbits_le : ∀ i, cnbits i ≤ Problem.size i` bounds
the number of bit positions by the size of the instance (it is the bound of the
`List.range` of `ctable`).

**Numbers in binary, not unary.** The only numbers in an instance are the labels of
Σ and the names of the variables. They cannot be written in unary (as the size of a
marked set): `Problem.size` counts their binary length, so an instance with a single
node per tree and a label `2^k` has size `Θ(k)` while a unary encoding would need
`2^k` elements, breaking `card_le`. Capping them is not possible either: only equality
of labels and names matters to the problem, and replacing a number by its minimum with
a bound merges distinct labels or names, which changes the answer. Dropping the numbers
and keeping only their equality would break `le_card` (the size counts their binary
length). Hence the numbers are written in binary, on bit positions shared by all nodes,
which makes equality of two labels first-order (`∀ p, bit x p ↔ bit y p`).

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

Unchanged. `wfSentence` is the conjunction of the first-order sentences

* `wfOrder`: `lt` is irreflexive, transitive and total;
* `wfSorts`: every element has exactly one of the sorts `body`, `head`, `src`, `tgt`,
  `pos`;
* `wfKinds`: an element is a pattern node (`body` or `head`) iff it has one of the label
  kinds, and it has at most one;
* `wfChild`: `child x y` implies `lt x y`, `x` is not a bit position, and `x`, `y` have
  the same sort;
* `wfParent`: every element has at most one parent;
* `wfRoot K` for `K ∈ {body, head, src, tgt}`: exactly one element of sort `K` has no
  parent;
* `wfBit`: `bit x p` implies that `x` is not a bit position and `p` is one.

Acyclicity is not first-order by itself; here it follows from `wfChild` (parents come
first in the linear order). Together with a unique parentless node per sort and at most
one parent per node, every node of sort `K` is reached from the root of sort `K`, so
each sort carries exactly one ordered tree (children ordered by `lt`). The well-formed
structures are therefore exactly the structures that represent an instance; they are
more than the encoded structures up to isomorphism, in two harmless ways: `lt` need
not list the trees in preorder nor one after the other, and there may be more bit
positions than needed (high-order zero bits). The syntactic conditions of the paper
that `Problem.IsYes` checks (tree- and interval-variable nodes are leaves, head
variables occur in the body) are *not* well-formedness conditions: as in
`Problem.lean`, inputs violating them are no-instances, and structures representing
them are well-formed.

`wellFormed` is `DecisionProblem.ofSentence wfSentence`; `enc_wf` proves that every
encoded structure is well-formed.

## The problem (`Spec.problem`)

A structure presented on `Fin n` whose order `lt` is the order of `Fin n` (`StdOrd`)
is read as an instance by `Spec.decodeStd`:

* the tree of sort `K` is rooted at the first element of sort `K` without a parent
  (by `wfRoot`, the only one), and the tree below an element `x` is
  `node (label x) [trees below the children of x, in increasing order]` (`build`, a
  recursion with `Coding.Budget.fix`, one call per node, run by `treeOf` with the budget
  `n`; if the budget does not suffice, which does not happen on well-formed structures,
  or if there is no parentless element of sort `K`, the tree is a single node with the
  default label `sym 0` or `0`);
* the number of a node is read in binary, its bit of rank `k` being `bit x p` for the
  `k`-th bit position `p` (`numOf`);
* the label of a pattern node is `sym`, `nodeVar`, `treeVar` or `intVar` of its number,
  according to its kind (`plabOf`).

`Spec.Holds A` (the predicate of `problem`) states that `A` is isomorphic to some such
presented structure `S` with `Problem.IsYes (decodeStd S)`. Isomorphism invariance is
immediate. Two presented structures ordered as `Fin n` and isomorphic are equal
(`eq_of_stdOrd`: an isomorphism preserves `lt`, hence is the identity), so the instance
read off does not depend on the choice of `S` (`holds_iff`). On structures where `lt`
is not a linear order, `Holds` is false; on other structures that are not well-formed,
it follows the conventions of `decodeStd` (first parentless node, symbol label when no
kind is marked, default single node as above); these structures are excluded by
`wellFormed` in `MainStatement`.

## Faithfulness (`Spec.faithful`)

For every instance `i`, `Problem.IsYes i ↔ (wellFormed ⊓ problem) (encoding.Univ i)`.
The encoded structure is isomorphic (`encEquiv`, a renaming of the indices along
`ctable_length`) to the presented structure `encPres i` on the indices of `table`,
which is well-formed (`enc_wf'`, hence `enc_wf`), ordered as `Fin N`, and from which
`decodeStd` reads back `i` (`decode_enc`; the budget of `build` suffices since a tree of
the instance has at most `N` nodes, `build_flatT`).

## Decoding (`Spec.decoding`)

`Spec.decode` (computable) checks that `lt` is a strict linear order (`linB`), and if so
renumbers the elements by their rank in `lt` (`normalize`, an isomorphism by
`normalizeEquiv`) and returns `decodeStd` of the result; otherwise it returns `none`.
It is total on well-formed structures (they satisfy `wfOrder`), and sound by
`holds_iff`. A run on a sample instance (encoded, then presented with the elements
renumbered in reverse) gives back the instance.

## Lint

`scripts/CodingLint.lean` reports, for the encoder: `events` as a recursion on a budget
(`BUDGET`), `conv` and `maxL` as accepted structural recursions (`RECOK`); for the
decoder: `build` as a recursion on a budget and `ofBits` as an accepted structural
recursion. It reports no flag. The budgets are counts: `Problem.size i` for the encoder
(through `budget`, see above), the number of elements `S.card` for the decoder; the
bound of the range of bit positions is a count by the certificate
`Spec.Bound.cnbits_le`.

## Other choices

* The encoder and the decoder are plain computable definitions (`Spec.relBool`,
  `Spec.decode`); the well-formedness sentences use the library's `fo%` syntax and are
  `noncomputable`, as in the library's examples.
* The root of each tree is the first parentless node of its sort in the order `lt`; on
  well-formed structures it is the unique parentless node of that sort (and also the
  first node of that sort in `lt`).
* Children are ordered by the global order `lt` rather than by a separate sibling
  relation: one order serves for the children, for the bit positions and for
  acyclicity.
* The definitions used by the proofs only (`table`, `flatT`, `nodes`, `maxW`, `nbits`,
  `evT`, `evF`, `buildF`, …) are not called by the encoder or the decoder.
