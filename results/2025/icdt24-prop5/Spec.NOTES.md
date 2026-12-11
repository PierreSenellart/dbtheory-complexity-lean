# Notes on `Spec.lean`

`Spec.lean` states Proposition 5 of Neider, Sabellek, Schmidt, Vehlken, Zeume, *Learning Tree
Pattern Transformations* (ICDT 2024): LearningTreeTransformations (decision version,
`s = 1` fixed, binary trees, binary alphabet; see `Problem.lean`) is NP-hard. The statement is

```lean
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
```

It is stated and not proved. Everything else (`encoding`, `encoding_size`, `faithful`,
`decoding`) is proved without `sorry`, and uses only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Vocabulary `L = Language.ltt`

Declared with the library's `fo_language` command (prefix `lt`), relational:

| symbol | arity | meaning |
|---|---|---|
| `ltLab x` | 1 | the node `x` has label `true` (otherwise its label is `false`) |
| `ltBud x` | 1 | `x` is a budget element (unary encoding of the bound `r`) |
| `ltFc x y` | 2 | `y` is the first (leftmost) child of `x` |
| `ltNs x y` | 2 | `y` is the next sibling of `x` (immediately to its right) |
| `ltPair x y` | 2 | `x` is the root of the source tree and `y` the root of the target tree of one example pair |

Choices:

* **Ordered trees as first-child / next-sibling.** Child order matters for ordered trees.
  It is represented by a functional next-sibling relation. A child-of relation with a
  separate order on siblings would also work, but it needs more relations and more
  conditions. With `fc`/`ns`, every node has at most one incoming edge, which keeps the
  well-formedness sentence local.
* **Labels.** The alphabet is `Bool` (`Problem.Sigma2`), so one unary relation is enough:
  `ltLab` holds exactly for the nodes labelled `true`.
* **Example pairs.** Each example pair gets its own copy of its two trees. `ltPair` links
  the root of the source tree to the root of the target tree. Equal pairs, or equal trees in
  different pairs, are not shared. Repeated pairs in the list therefore give separate copies.
  This changes nothing, because `IsYes` does not depend on the order of the list or on
  repetitions in it.
* **No linear order** is part of the vocabulary.

## Encoding (`encoding : Encoding L Problem.Instance`)

* **Universe** `Univ I = {a // a ∈ addrFinset I} ⊕ Fin (budget I)`.
  * A node is identified by its *address* `(q, b, rp) : ℕ × Bool × List ℕ`. Here `q` is the
    index of the example pair, `b` is the side (`false` = source tree `tᵢ`, `true` = target
    tree `tᵢ⋆`), and `rp` is the path from the root, *reversed* (`j :: rp` is the `j`-th child,
    counted from 0, of the node at `rp`). Reversed paths make the first-child and next-sibling
    relations a test on the head of the list. `addrFinset I` holds exactly the addresses of
    existing nodes. It is computed by a preorder enumeration (`pathsT`/`pathsL`,
    `addrsFrom`), proved to be duplicate-free and to have exactly `Σ (|tᵢ| + |tᵢ⋆|)` elements.
  * `budget I = min r (size I)` budget elements.
* **Relations** (`encRel`, computable, `Bool`-valued):
  * `ltLab (inl a)` holds iff the node at `a` has label `true`;
  * `ltBud` holds exactly on the `inr` elements;
  * `ltFc (inl a) (inl b)` holds iff `b = (q, b, 0 :: rp)` where `a = (q, b, rp)`;
  * `ltNs (inl a) (inl b)` holds iff `a = (q, b, j :: rp)` and `b = (q, b, (j+1) :: rp)`;
  * `ltPair (inl a) (inl b)` holds iff `a = (q, false, [])` and `b = (q, true, [])`;
  * budget elements are in no other relation.
* **Size.** `encoding.size = Problem.size` holds by definition (`encoding_size` is `rfl`).
  `Problem.size` is the total number of nodes plus the bit length `Nat.size r` of `r`.
  * Let `N` be the total number of nodes. The universe has `N + min r (N + Nat.size r)`
    elements.
  * `card_le`: the universe has at most `2 · size` elements.
  * `le_card`: `size ≤ card`. If `r ≤ size`, this follows from `Nat.size r ≤ r`. Otherwise the
    budget alone has `size` elements.

### The bound `r`: unary, capped

Writing `r` in unary as such would break `card_le`, since `r` can be exponential in its bit
length. As the instructions allow, the encoder first caps `r` at `size I`, which is
polynomial (linear) in the size, and writes `min r (size I)` in unary as the number of
`ltBud` elements.

The cap does not change the answer (`isYes_iff`):

* An instance has at most `size I` pairs (`length_le_size`: every tree has at least one
  node).
* Every instance whose trees are all binary is explained by `trivialSet I`. This is the set
  of variable-free transformations `tᵢ ⇝ tᵢ⋆`, one per example pair, of at most `#pairs`
  elements.
* So when `r ≥ size I`, the bound is not a constraint either way.

A bound smaller than `size I` (for example the number of pairs) would also have kept the
answer. However, `le_card` then fails for instances with few nodes and a huge `r`: the
universe must grow at least polynomially with `Nat.size r`. With the cap `size I`, the budget
alone supplies those elements.

## The problem on structures (`problem`)

`problem A` is `Solvable A`:

* `A` is finite, and
* there are maps `τ : A → STree` and `σ : A → List STree` that are `Consistent` with the
  structure:
  * the label of `τ x` is `true` iff `ltLab x`;
  * the children of `τ x` are `σ c` for every first child `c` of `x`, and are `[]` if `x`
    has no first child;
  * `σ x = τ x :: σ y` for every next sibling `y` of `x`, and `σ x = [τ x]` if `x` has none.

  So `τ x` is the tree rooted at `x`, and `σ x` is the list of the trees rooted at `x` and at
  its right siblings;
* for every `ltPair x y`, the trees `τ x` and `τ y` are binary; and
* there is a set `Γ` of valid transformations (`Transformation.Valid`) with
  `Γ.encard ≤ #{x | ltBud x}` and `ExplainsIn Γ 1 (τ x) (τ y)` for every `ltPair x y`.

The concrete notions (`IsBinary`, `Transformation`, `ExplainsIn`, …) are taken from
`Problem.lean` unchanged.

Points worth noting:

* **Reading trees off a structure** is existential, but its meaning is fixed:
  * `OTree` is inductive (finite), so consistent maps exist only if there are no cycles
    along `fc`/`ns`. The size of `σ` strictly decreases along every `fc`/`ns` edge.
  * They are unique when they exist (`consistent_unique`).
  * On cyclic structures, `problem` is false.
  * `problem` is isomorphism-invariant (`solvable_of_equiv`).
* **Binary trees.** Following `Problem.IsYes`, being binary is part of the yes-condition and
  not of well-formedness. Instances may contain arbitrary ordered trees, and the encoding
  represents them all. An instance with a non-binary tree is a no-instance of both the
  concrete and the abstract problem. Moving "binary" into `wfSentence` would not change
  `wellFormed ⊓ problem`, because `problem` already requires it.
* **The bound** is the number of `ltBud` elements, compared with `Γ.encard` in `ℕ∞` exactly
  as in `IsYes`.

## Well-formedness (`wfSentence`, `wellFormed`)

`wfSentence` is a first-order sentence, written with the library's `fo%` syntax. It is the
conjunction of the following conditions, and `realize_wfSentence` proves that it means
exactly `WF A`:

1. budget elements carry no label and are in no `fc`, `ns` or `pair` fact;
2. `fc` is functional (at most one first child);
3. `ns` is functional (at most one next sibling);
4. `fc` is injective (a node is the first child of at most one node);
5. `ns` is injective (a node is the next sibling of at most one node);
6. no node is both a first child and a next sibling;
7. a node that has a next sibling is itself a first child or a next sibling, so roots have no
   siblings and each tree is separate;
8. the endpoints of `pair` are roots (neither a first child nor a next sibling);
9. every root that is not a budget element occurs in some `pair` fact;
10. `pair` is functional,
11. injective, and
12. one-sided (a root is not both a source and a target root).

Every encoded instance satisfies `wfSentence` (`wf_encoding`).

Conversely, take a finite structure that satisfies `wfSentence` and has no cycle along
`fc`/`ns`. Its non-budget elements form one ordered tree per root, and the roots are matched
by `pair`. So it represents an instance: the pairs of trees at the endpoints of `pair`, with
the number of budget elements as the bound. This is the instance the decoder returns. It may
differ from a literal image of `encoding`, because the encoder writes the capped bound
`min r (size I)`. The absence of cycles (equivalently, that every node reaches a root
by following predecessors) is not first-order. It is therefore left out of the sentence and
handled by `problem`, as described above. A well-formed structure with a cyclic component is
a no-instance of `wellFormed ⊓ problem`, and the decoder maps it to a no-instance.

## Faithfulness (`faithful`)

`IsYes I ↔ (wellFormed ⊓ problem) (encoding.Univ I)`. The proof shows three things:

* the actual subtrees (`treeE`, `sibsE`) are consistent with the encoded structure
  (`encoding_consistent`), so by uniqueness they are the only consistent reading;
* the `ltPair` facts list exactly the pairs of the instance (`pairs_iff`), and the budget has
  `min r (size I)` elements (`card_bud`);
* capping `r` keeps the answer (`isYes_iff`).

## Decoding (`decoding`)

`decode : FinPresentation L → Option Instance` is computable:

1. **Well-formedness test.** `WFB S` is the list of conditions of `WF`, written with the
   relation table `S.relBool` (`wfb_iff : WFB S ↔ WF (Fin S.card)` holds by `Iff.rfl`). It is
   decided by finite enumeration over `Fin S.card` (at most three nested quantifiers). If it
   fails, `decode` returns `none`.
2. For each element `x`, find its first child and next sibling (`fcOf`, `nsOf`): the first
   element, in the order of `Fin n`, in relation `ltFc` / `ltNs` with `x`.
3. **Reading the trees** (`readTrees`). The list of the trees rooted at `x` and at its right
   siblings is computed by a recursion written with `Coding.Budget.fix`: the value at `x` is
   `node (label x) (value at the first child) :: (value at the next sibling)`, with `[]` for
   a missing first child or next sibling. Every call spends one unit of the budget. The
   computation is started with `Coding.Budget.run … S.card`, i.e. with a budget of as many
   calls as the structure has elements. `sibsD S x` is the result (`[]` if the budget runs
   out), and `treeD S x` is its first tree.
4. Check the conditions of `Consistent` for these readings (`ConsistentD`, decided by finite
   enumeration; `DecidableEq` on trees is defined in the file).
5. If the check succeeds, return the instance whose pairs are `(treeD x, treeD y)` for all
   `ltPair x y` (in the order of `Fin n`) and whose bound `r` is the number of `ltBud`
   elements. Otherwise return a fixed no-instance (`noInstance`, whose source tree has a node
   with three children).

`total`: on a well-formed structure the test of step 1 succeeds (`realize_wfSentence`), and
`decode` returns `some`.

`sound`: on structures that are not well-formed `decode` returns `none`, and there is nothing
to show. On well-formed structures:

* If `ConsistentD` holds, the readings `treeD`/`sibsD` are consistent, hence they are the
  only consistent readings (`consistent_unique`), and the decoded instance has the same
  answer as the structure.
* If a consistent reading `τ, σ` exists, the budget suffices and the recursion computes it
  (`readD_eq`), so `ConsistentD` holds. Hence when the check fails, no trees can be read and
  `problem` is false, as is `IsYes noInstance`.

Why the budget suffices (`fixAux_readStep`, `numNodesList_le`): the recursion started at `x`
makes exactly `numNodesList (σ x)` calls, one per node of the trees it reads. In a
well-formed structure every element has at most one incoming first-child / next-sibling edge
(`edge_unique`). With a consistent reading the edge relation has no cycle. So the elements
reachable from the first child and from the next sibling of `x` form disjoint sets
(`reach_total`), neither of which contains `x`, and `numNodesList (σ x)` is at most the number
of elements reachable from `x`, hence at most `S.card`. Well-formedness is needed here: on a
structure where two nodes share a first child, the trees read can have exponentially many
nodes. This is why the decoder tests it first.

The decoded `r` is the number of budget elements. It is not the inverse of the cap, and it
does not need to be, because `problem` reads the bound in the same way.

## Changes from the previous statement

The previous statement was rejected by the lint of the decoder: its function `readAux`
unfolded the trees to depth `S.card` by a structural recursion with two recursive calls on
the same path (first child and next sibling), which can make exponentially many calls. The
changes are confined to the decoder:

* `readAux` is replaced by `readTrees`, a recursion on a budget (`Coding.Budget.fix`) started
  with the budget `S.card`, which the linter recognizes as a count. `treeD` and `sibsD` are
  now read off its result. `readStep` is the same step function, named for the proofs
  (`readTrees_eq` is `rfl`).
* `decode` now first tests well-formedness (`WFB`) and returns `none` on structures that are
  not well-formed. The previous decoder handled every structure, but it needed no budget.
  With a budget it cannot: on a structure that is not well-formed (for instance one where
  two nodes share a first child) a consistent reading can exist whose trees are too large
  for any polynomial budget. `Decoding.total` only asks for `some` on well-formed structures,
  so this is allowed.
* The proof of soundness now shows that the budget suffices on well-formed structures with a
  consistent reading (`fixAux_readStep`, `numNodesList_le`, `edge_unique`, `reach_total`),
  in place of the depth argument of the old `readAux_eq`. No theorem of the namespace
  `Spec.Bound` is needed: the budget `S.card` is a count as it stands.

The vocabulary, the encoding, the problem on structures, the well-formedness sentence and
`faithful` are unchanged. `scripts/lint-sides` asks only for the decoder of this hardness
statement. The linter still reports items on the encoder side (mutual recursions in
`pathsT`/`pathsL` and in `Problem.OTree.numNodes`, and `subR`), which this check does not
require.

## Other choices

* **`L` is declared in this file.** The library's catalog has no vocabulary for ordered
  labelled trees.
* **Finiteness** is part of `Solvable`, as in the library's tutorials. Cardinality bounds
  are only meaningful on finite structures.
* `s` is `Problem.s = 1` throughout; it is not part of the structure.
