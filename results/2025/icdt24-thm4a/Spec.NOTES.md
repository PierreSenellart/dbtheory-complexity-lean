# Notes on `Spec.lean`

`Spec.lean` states Theorem 4, item 1, of *Learning Tree Pattern Transformations*
(LearningTreeTransformations with `s ≝ 1` is NP-complete) for the decision version
`Problem.IsYes`. It uses the library's notions: a relational vocabulary, a decision problem on
finite structures, a first-order well-formedness sentence, a size-honest `Encoding`, and a
computable `Decoding`. The statement is

```lean
def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)
```

Everything except `MainStatement` is proved: `encoding_size`, `faithful` and `decoding`.

## Vocabulary (`Spec.L = Language.treePairs`)

| Symbol | Arity | Meaning |
|---|---|---|
| `node` | 1 | the element is a node of one of the trees |
| `pos` | 1 | the element is a bit position |
| `pair` | 1 | the element is an example pair `(tᵢ, tᵢ⋆)` |
| `mark` | 1 | the element belongs to the marked set whose cardinality is the bound `r` |
| `anc u v` | 2 | node `u` is a proper ancestor of node `v` |
| `sib u v` | 2 | `u` and `v` are children of the same node, with `u` to the left of `v` |
| `bit u q` | 2 | bit `q` of the binary representation of the label of node `u` is `1` |
| `posLt q q'` | 2 | bit position `q` is less significant than `q'` |
| `fst p u` | 2 | node `u` is the root of the source tree `tᵢ` of pair `p` |
| `snd p u` | 2 | node `u` is the root of the target tree `tᵢ⋆` of pair `p` |

## The encoding (`Spec.encoding`)

The universe `Univ I` of an instance `I = (pairs, r)` with `n = pairs.length` is a subtype of
`Elem`. It contains:

* `node i s rv` for every pair `i < n`, side `s` (`false` = source tree `tᵢ`, `true` = target
  tree `tᵢ⋆`), and every node of that tree. The node's position `v ∈ ℕ*` (as in
  `OTree.subtree?`: the `j`-th child of `v` is `v j`, counting from `0`) is stored reversed,
  `rv = v.reverse`.
* `pos k` for every `k < Problem.size I`: the bit positions.
* `pair i` for every `i < n`.
* `mark k` for every `k < min r n`.

The relations (`Spec.relBool`, computable, `Bool`-valued):

* `anc`: same pair and side, and the position of the first node is a proper prefix of the
  position of the second.
* `sib`: same pair and side, same parent position, and a smaller last step.
* `bit (node i s rv) (pos k)`: `testBit` of the node's label at `k`.
* `posLt (pos k) (pos k')`: `k < k'`.
* `fst (pair i) (node i false [])` and `snd (pair i) (node i true [])`.
* `node`, `pos`, `pair`, `mark`: the sort of the element.

`Fintype (Univ I)` comes from an explicit enumeration `elemList I`, so the encoder can be
evaluated. The nodes of a tree `t` are listed by `pathsE t B`: the root `[]`, followed by the
reversed positions of the other nodes in preorder. Those are computed by `goB`, a recursion
written with `Coding.Budget.fix`. Its argument `(rv, j, cs)` stands for the list of trees `cs`,
the children `j, j + 1, …` of the node at the reversed position `rv`. On `[]` it returns `[]`.
On `.node _ cs' :: rest` it makes two recursive calls, one on `(j :: rv, 0, cs')` (the
children of the first tree) and one on `(rv, j + 1, rest)` (its right siblings), and returns
`(j :: rv) :: (r₁ ++ r₂)`. A list of trees with `N` nodes in all takes `2 * N + 1` calls. The
encoder runs it with the budget `2 * size I + 1`, which suffices for every tree of `I`
(`Spec.goB_run`, `Spec.pathsE_eq`). `goT`/`goF` give the same function by plain mutual
recursion; they are used in the proofs only.

### Choices made in the encoding

1. **Every tree gets its own nodes.** Each tree of each pair is copied into the structure, even
   when trees or whole pairs repeat. Repetitions count in `Problem.size`. Sharing them would
   compress the instance and break the `le_card` bound.

2. **Tree shape through the ancestor relation.** A tree is given by its proper-ancestor
   relation `anc`, and the parent relation is derived from it (`Spec.Child`). With a parent
   relation alone, "is a forest" (acyclicity, finite depth) is not first-order. With the
   ancestor relation it is: a strict order in which the ancestors of every node form a chain.
   On finite structures, that is exactly a forest.

3. **Ordered children through a left-sibling order.** The order of children is the relation
   `sib`. It is a strict order, relates only children of a common node, and is linear on the
   children of each node. A transitive order is used rather than a "next sibling" relation, so
   that "the list of children in order" is first-order checkable.

4. **Labels in binary, on shared bit positions.** Labels are in `Σ = ℕ` and count with their
   binary length in `Problem.size`. A unary encoding of labels would break `card_le`. Capping
   them would change the answer, since it can merge distinct labels. So each label is written
   in binary. There is one shared, linearly ordered set of bit positions, and `bit u q` gives
   the bits. On a structure, the label of a node is the number whose bit `k` is set exactly
   when the node's bit at the position of rank `k` is set (`Spec.HasLabel`, with
   `Spec.rank q` the number of positions below `q`). Labels are therefore read exactly; they
   are not just compared for equality.

5. **The bound `r`: capped, then unary.** `r` counts in binary in `Problem.size`, so a plain
   unary encoding would break `card_le`. The encoder first caps it to `min r n`, where `n` is
   the number of pairs (`n ≤ Problem.size I`). It then writes the capped value in unary, as the
   number of `mark` elements. The cap does not change the answer
   (`Spec.isYes_iff_cap`): if `r ≥ n`, one transformation per pair suffices, rewriting the
   whole source tree into the whole target tree (`Spec.wholeTransformation`, a pair of
   variable-free patterns matched at the root). The paper notes the same fact: "the problem is
   trivial if `r ≥ n`".

6. **Number of bit positions: `Problem.size I`.** This bounds the binary length of every label.
   It also keeps the universe at least as large as the declared size. That matters because
   `Problem.size` includes `Nat.size r`, which the capped unary encoding of `r` does not
   represent; with fewer elements, `le_card` would fail for huge `r`. Unused high positions
   are leading zeros. Size bounds: `size I ≤ |Univ I| ≤ 4 · (size I + 1)`.

7. **Pairs are unordered.** The pairs are a set of `pair` elements. `Problem.IsYes` only
   quantifies over the members of the list of pairs, so their order and multiplicity do not
   change the answer. In the encoding, pair `i` is the `i`-th entry of the list. The decoder
   lists pairs in the order of the presented universe.

8. **`s = 1` is not encoded.** It is the fixed constant `Problem.s`, used directly by the
   problem.

## The problem on structures (`Spec.problem`)

`Spec.Holds A` holds when there is a list `Γ` of valid tree pattern transformations
(`Transformation.IsValid`) such that:

* `Γ.length` is at most the number of marked elements;
* for every `p`, `u`, `w` with `fst p u` and `snd p w`, there are trees `t` and `t'` with
  `Repr u t`, `Repr w t'` and `Problem.Explains Γ Problem.s t t'`.

`Repr u t` (with `ReprList`) says that the subtree of the structure rooted at `u` is the ordered
labelled tree `t`:

* the label of `u` is the root label of `t` (`HasLabel`);
* the children of `u`, listed in `sib` order (`ChildList`), represent the children of `t` in
  order.

All notions come from the relations through an isomorphism `A ≃[L] B`, so `Holds` is invariant
under isomorphism (`Spec.holds_map`). On well-formed structures, `Repr u` determines a unique
tree.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence, the conjunction of nine clauses. `Spec.realize_wfSentence`
proves it equivalent to the predicate `Spec.WF`:

* `WFSorts`: every element has exactly one of the sorts `node`, `pos`, `pair`, `mark`.
* `WFTypes`: `anc`, `sib` ⊆ node × node; `bit` ⊆ node × pos; `posLt` ⊆ pos × pos; `fst`,
  `snd` ⊆ pair × node.
* `WFPosOrder`: `posLt` is a strict linear order on the positions.
* `WFForest`: `anc` is irreflexive and transitive, and the ancestors of any node are pairwise
  comparable.
* `WFSib`: `sib` is irreflexive and transitive. It only relates two children of a common node,
  and it is total on the children of each node. (`Child z x` is
  `anc z x ∧ ¬∃ w, anc z w ∧ anc w x`.)
* `WFPairs`: every pair has exactly one `fst` node and exactly one `snd` node.
* `WFRoots`: those nodes are roots (they have no ancestor).
* `WFCover`: every root is the `fst` or `snd` node of some pair.
* `WFRoles`: a root belongs to at most one pair and has only one role.

The well-formed finite structures are thus the disjoint unions of pairs of ordered, labelled
trees, together with a linearly ordered set of bit positions and a marked set. Every encoded
instance is well-formed (`Spec.enc_wf`). The image of the encoding is a little smaller in two
ways. A well-formed structure may have any number of bit positions, as long as there are
enough for its labels. It may also have any number of marks, whereas the encoding produces
`min r n`.

## Faithfulness (`Spec.faithful`)

For every instance `I`, `IsYes I ↔ (wellFormed ⊓ problem) (encoding.Univ I)`. Proved in
`Spec.holds_enc` together with `Spec.enc_wf`.

## The decoder (`Spec.decoding`)

`Spec.decode` takes a `FinPresentation` and:

1. decides `WF` computably (all quantifiers range over `Fin card`), and returns `none` if it
   fails;
2. reads each node's label from its bits: the rank of a position is the number of positions
   below it, and the label is `Σ 2^k` over the ranks `k` of the positions whose bit is set;
3. lists the children of a node by sorting them on their number of left siblings;
4. reads the tree rooted at a node `u` with `readTreeB`, a recursion written with
   `Coding.Budget.fix`: the recursive call is mapped over the children of `u`
   (`List.mapM`), and the results become the children of a node labelled `labelD u`. Each
   node of the tree takes one call. The decoder runs it with the budget `card`. On a
   well-formed structure this suffices: a node and its descendants number at most `card`,
   and the sets of descendants of distinct children of a node are disjoint
   (`Spec.sum_subD_lt`, `Spec.readTreeAux`, `Spec.repr_readTree`). If the budget ran out, the
   result would be a single node; this never happens on well-formed structures;
5. builds one pair of trees for each `pair` element, from its `fst` and `snd` roots;
6. takes `r` to be the number of marked elements.

It is a plain computable `def`. `decode_sound` shows that the decoded instance is a yes-instance
exactly when the presented structure satisfies `problem`. `decode_total` shows that every
well-formed presentation decodes.

## Changes from the previous statement

The previous statement was rejected by the lint of the encoder and the decoder
(`previous/REPORT.md`). The vocabulary, the problem on structures (`Spec.Holds`,
`Spec.problem`), the well-formedness condition (`Spec.WF`, `Spec.wfSentence`,
`Spec.wellFormed`), and the structure that an instance is encoded as are all unchanged. The
encoded universe, its elements, and its relations are the same as before. Only the way the
encoder and the decoder compute them changed:

* **Node enumeration (encoder).** The mutual recursion `paths`/`pathsL` is replaced by `goB`
  (see above), a single recursion on a budget. Its recursive calls receive arguments built from
  the parameter with constructors and `+` only, and their results are combined with `::` and
  `++`. The positions are now produced already reversed, so `elemList` no longer reverses
  them. The order of the list changed, but only membership and length matter.
* **The size of the instance (encoder).** The encoder still uses `Problem.size I`, as the
  number of bit positions and in the budget of `goB`. It calls it through the alias
  `Spec.instSize`, defined as `Problem.size` itself (eta-reduced). The linter's rules say that
  `Problem.size` is a count whose definition is not traversed. As implemented, though, the
  linter traverses the body of a definition of `Problem` whenever that definition is applied
  to arguments. Applying `Problem.size I` directly therefore reached the well-founded
  recursion `Problem.OTree.size` (the flag on `Problem.lean:47`). Through the alias, the
  constant `Problem.size` appears unapplied, its body is not traversed, and `instSize I` is
  still recognized as a count. The value computed is the same.
* **Reading trees (decoder).** `readTree f u` (a depth-bounded recursion whose result was used
  under `List.map`) is replaced by `readTree u`, computed with `readTreeB` on a budget of
  `card` (see above). The decoded instance is the same as before on well-formed structures.

No `Spec.Bound` theorem was needed: every budget and bound is already recognized as a count.
