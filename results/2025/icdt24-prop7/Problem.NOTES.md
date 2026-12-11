# Notes on `Problem.lean`

Paper: Neider, Sabellek, Schmidt, Vehlken, Zeume, *Learning Tree Pattern Transformations*.
Formalized problem: the decision version (footnote 2: "Is there such a set Γ?") of
**LearningTreeTransformations** (Section 3), restricted as in **Proposition 7**: `s = 3`,
`r = 2`, all examples are binary trees.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `OTree α` | Σ-labelled ordered tree (Section 2, "Trees and tree patterns"): a prefix-closed `V ⊆ ℕ*` with labelling `ℓ : V → Σ`, children ordered by the order on `ℕ`. Represented up to isomorphism as a rose tree (label + ordered list of children). |
| `OTree.IsSubtree` | the subtree `t_v` rooted at a node `v`. |
| `OTree.LabelOccurs` | "a label/variable occurs in a tree (pattern)". |
| `OTree.IsBinary` | "binary tree" (Proposition 7: "all examples are binary trees"). |
| `OTree.AtSomeNode P t t'` | condition 1 of the semantics of transformations: `context(t, ν)` and `context(t⋆, ν⋆)` are isomorphic, with `ν`, `ν⋆` at the same position, and the subtrees `t_ν`, `t⋆_ν` are related by `P`. |
| `Tree` | Σ-labelled trees with `Σ = ℕ`. |
| `PLabel`, `Pattern` | tree pattern: a `Σ ⊎ N ⊎ T`-labelled tree (labels, node variables, tree variables). |
| `Pattern.WellFormed` | "T-labelled nodes must be leaves". |
| `MatchesAtRoot β θ σ t` | a match `μ` of `σ` into `t` whose root is the root of `t` (conditions 1–4 of a match), with the values of node variables (`β`) and tree variables (`θ`) made explicit. |
| `Transformation`, `Transformation.Valid` | tree pattern transformation `ρ : σ ⇝ σ⋆` (body, head), "all variables occurring in σ⋆ also occur in σ". |
| `Transforms ρ t t'` | `t ⇝ρ t⋆` (semantics, conditions 1 and 2(i),(ii)). |
| `StepsAtMost Γ k t t'` | `t ⇝^k_Γ t⋆`: transformed with transformations from `Γ` in at most `k` steps. |
| `Instance` | input "pairs `(t₁,t⋆₁),…,(tₙ,t⋆ₙ)` of ordered, labelled trees"; `s` and `r` are fixed, hence not part of the input. |
| `s`, `r` | the fixed values `s = 3`, `r = 2` of Proposition 7. |
| `IsYes` | "Is there a set Γ of at most r tree pattern transformations such that `tᵢ ⇝^s_Γ t⋆ᵢ` for all i?", plus the binary-tree restriction. |
| `size`, `bitLength` | instance size (see below). |

## Modeling choices

1. **Restriction to binary trees is in `IsYes`.** `Instance` is any list of pairs of trees;
   an instance in which some example tree (source or target) is not binary is a
   no-instance. Only the example trees are required to be binary; patterns and
   intermediate trees are unrestricted, as in the paper.
2. **"Binary tree"** is taken to mean that every node has at most two children. The paper
   does not define the term; its constructions use trees in which every node has 0 or 2
   children, which are binary in this sense.
3. **Alphabet.** `Σ = ℕ` (an infinite alphabet from which instance labels are drawn;
   patterns and intermediate trees may use any label of `Σ`). Node variables and tree
   variables are each indexed by `ℕ`; the three kinds are kept disjoint by the
   constructors of `PLabel`. The paper leaves Σ unspecified and lets examples use
   arbitrarily many distinct labels (e.g. `a_{C,p_i}`, `b_{C,p_i}`).
4. **Trees up to isomorphism.** Trees are rose trees, so equality is isomorphism of ordered
   labelled trees. All conditions of the paper (isomorphic subtrees for tree variables,
   isomorphic contexts) are invariant under isomorphism, so this loses nothing. Trees
   (and patterns) are finite.
5. **Matching (condition 4).** Condition 4 ("if v has children u₁<…<u_k then μ(v) has
   exactly the children μ(u₁)<…<μ(u_k)") is applied to nodes labelled with a label of Σ or a
   node variable, including leaves (k = 0: such a leaf is matched to a leaf). Nodes
   labelled with a tree variable are matched to an arbitrary node and capture its
   subtree. Read literally, condition 4 would also force tree-variable leaves to match
   leaves, contradicting Examples 1 and 17 of the paper, where tree variables capture
   non-trivial subtrees; Claim 28(b)(i) in Appendix D confirms that non-tree-variable
   leaf positions of a pattern must be leaves of the tree. With condition 4, a match is
   determined by the image of the pattern root and follows positions, so it is
   automatically injective; injectivity therefore needs no separate condition.
6. **Consistency of variables.** Conditions 2 and 3 of a match (consistent node / tree
   variables) and conditions 2(i),(ii) of the semantics of transformations (same label /
   isomorphic subtree for a variable in body and head) are expressed jointly by a single
   valuation `β : ℕ → ℕ` (labels of node variables) and `θ : ℕ → Tree` (subtrees of tree
   variables) shared by the body match and the head match. Since every variable of the
   head occurs in the body (validity), this is equivalent to the paper's formulation.
7. **Transformations as data.** A set Γ of at most `r` transformations is represented by a
   list of length at most `r`; each element must satisfy `Transformation.Valid` (tree
   variables only at leaves of body and head; every head variable occurs in the body).
8. **"At most s steps"** includes 0 steps (a pair with `tᵢ = t⋆ᵢ` is explained by any Γ).
   Intermediate trees are arbitrary Σ-labelled trees (not required to be binary).
9. **Size.** `size` adds, for each example pair, 1, and for each node of both trees of the
   pair, 1 plus the length of the binary representation of its label
   (`bitLength n = ⌊log₂ n⌋ + 1`, with `bitLength 0 = 1`). The numbers `s` and `r` are
   constants and do not contribute.
