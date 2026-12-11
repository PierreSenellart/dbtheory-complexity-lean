# Notes on `Problem.lean`

The problem is the one in Theorem 14 of the full version (Section 4 and Appendix C):
given a tree pattern transformation `ρ : σ ⇝ σ⋆` with interval variables, where each
interval variable occurs at most once in `σ` and at most once in `σ⋆`, and two trees
`t`, `t⋆`, decide whether `t ⇝ρ t⋆`.

## The definitions and the paper definitions they formalize

| Lean | Paper |
|---|---|
| `OTree α` | Σ-labelled ordered tree (Section 2, "Trees and tree patterns"): a prefix-closed `V ⊆ ℕ*` with a labelling `ℓ : V → Σ`. |
| `OTree.labels`, `OTree.weight`, `OTree.LeavesOnly` | Helper functions (all node labels in preorder; weighted node count; "nodes with a label in P are leaves"). |
| `PLabel` | The label set `Σ ⊎ N ⊎ T ⊎ I` of tree patterns with interval variables (Section 4). |
| `Pattern`, `Pattern.WellFormed` | Tree pattern with interval variables: a `Σ ⊎ N ⊎ T ⊎ I`-labelled tree whose `T`- and `I`-labelled nodes are leaves. |
| `Pattern.ivarCount` | Number of occurrences of an interval variable in a pattern (for the restriction of Theorem 14). |
| `PLabel.IsVar` | Being an element of `N ⊎ T ⊎ I`. |
| `Valuation` | The values given by the matches to the variables: a label per node variable, a subtree per tree variable, a sequence of subtrees per interval variable. |
| `MatchTree`, `MatchForest` | Matches of a tree pattern with interval variables (Section 2, conditions 1–4, and Section 4, conditions (iv), (v), disjointness and singleton images). |
| `RootMatch` | A match of a pattern "with root ν" at a node ν that has a parent. |
| `InContext` | Condition 1 of the transformation semantics: `context(t, ν)` and `context(t⋆, ν⋆)` are isomorphic (ν, ν⋆ at the same position). |
| `Transforms` | `t ⇝ρ t⋆` for `ρ : σ ⇝ σ⋆` (Section 2, "Tree pattern transformations", conditions 1 and 2; extended to interval variables "analogously", Section 4). |
| `Instance` | Input: a transformation (body `σ`, head `σ⋆`) and a pair of trees `(t, t⋆)`. |
| `size` | Size of the input (see below). |
| `IsYes` | Yes-instances: the input is a transformation with the restriction of Theorem 14, and `t ⇝ρ t⋆`. |

## Modeling choices

1. **Trees.** Trees are the inductive type `OTree α := node : α → List (OTree α) → OTree α`
   (a label and the ordered list of children), instead of prefix-closed subsets of `ℕ*`.
   Equality of `OTree`s is isomorphism of labelled ordered trees. The paper only uses trees
   up to isomorphism (contexts, subtrees and interval contents are compared up to
   isomorphism), so nothing is lost.
2. **Labels and variables.** The alphabet `Σ` and the sets `N`, `T`, `I` are each
   represented by `ℕ`; the four kinds are kept apart by the constructors of `PLabel`.
   The alphabet is not a separate part of the input: it is the set of labels that occur.
3. **Matches through a valuation.** The paper defines a match as an injective map `µ` from
   pattern nodes to (sets of) tree nodes. With condition 4 (children of a `Σ`/`N`-labelled
   pattern node are mapped exactly onto the children of its image, in order), a match with
   root `ν` is determined top-down. `MatchTree`/`MatchForest` describe it structurally:
   a pattern node goes to one tree node; among siblings, an interval-variable node takes a
   contiguous, possibly empty, block of consecutive children (condition (iv)), and every
   other pattern node takes exactly one child. Disjointness of images and injectivity then
   hold automatically. The consistency conditions (2, 3, (v)) inside each pattern, and
   conditions 2(i), 2(ii) between body and head (and their analogue for interval
   variables, which the paper covers by "defined analogously"), are expressed by one
   common `Valuation θ` that both matches must agree with. Because every variable of the
   head also occurs in the body, this is equivalent to the paper's pairwise conditions.
   The valuation exists only in `IsYes` and is not part of the instance.
4. **Condition 4 for `T`/`I` leaves.** Condition 4 is read as applying to `Σ`- and
   `N`-labelled pattern nodes. A tree-variable leaf captures a whole subtree, and the
   nodes of an interval may have any children. So a `Σ`/`N`-labelled pattern node with
   `k` children matches only tree nodes with exactly `k` children (a `Σ`/`N` leaf matches
   only leaves), as Requirement 2 of Section 2 says. A `T`- or `I`-labelled leaf matches
   with no restriction on the children of its image. (Read word for word, condition 4
   would also force tree variables to match only leaves, which goes against all of the
   paper's examples.)
5. **Root of the match.** In `t ⇝ρ t⋆`, the root of `σ` is mapped to the singleton
   `{ν}` and the root of `σ⋆` to `{ν⋆}`. The paper does not address patterns whose root is
   an interval variable. We read condition (iv) literally: such a root is mapped to a
   one-element interval `{ν}`, so `θ(Z) = [t_ν]`, and `ν` must be a child of some node,
   that is, not the root of the tree. Hence `Transforms` has two cases. In the first,
   `ν` is the root of `t` and `ν⋆` the root of `t⋆`; both roots are matched by
   `MatchTree`, which does not allow an interval-variable root. In the second, `ν` is a
   non-root node at the same position as `ν⋆`, the contexts are equal (`InContext`), and
   the roots are matched by `RootMatch`, which allows an interval-variable root as
   described.
6. **Contexts.** "`context(t, ν)` and `context(t⋆, ν⋆)` are isomorphic (in particular ν and
   ν⋆ have the same positions)" becomes the inductive `InContext`. `t⋆` is `t` with the
   subtree at one position replaced, and every node outside that subtree keeps its label
   and its ordered children.
7. **Input restrictions moved into `IsYes`.** `Instance` carries only data: two patterns
   and two trees. The following conditions on the input are part of `IsYes`, so an input
   that breaks one of them is a no-instance:
   - `T`- and `I`-labelled nodes of `σ` and `σ⋆` are leaves (definition of tree patterns
     with interval variables);
   - every variable (node, tree or interval variable) that occurs in `σ⋆` also occurs in
     `σ` (definition of tree pattern transformations);
   - every interval variable occurs at most once in `σ` and at most once in `σ⋆` (the
     restriction in Theorem 14).
8. **Size.** `size` adds up, over all nodes of `σ`, `σ⋆`, `t` and `t⋆`, the value
   `1 + (bit length of the node's label or variable index)`. This is the number of nodes
   of the four trees, plus the binary encoding length of every label and variable name.
   The paper gives no explicit encoding.
