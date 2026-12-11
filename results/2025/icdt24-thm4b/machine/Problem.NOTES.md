# Notes on `Problem.lean`

Paper: Neider, Sabellek, Schmidt, Vehlken, Zeume, *Learning Tree Pattern Transformations*.
The problem is the one in Theorem 4, item 2: the decision version (footnote 2: "Is there
such a set Γ?") of **LearningTreeTransformations** (Section 3), with `s = 3` and `r = 2` fixed.
So the input is only the list of example pairs.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Tree α` (`node : α → List (Tree α) → Tree α`) | Section 2, "Trees and tree patterns": a Σ-labelled ordered tree (prefix-closed `V ⊆ ℕ*` with a labelling `ℓ : V → Σ`, children ordered by the order on ℕ). |
| `Tree.label`, `Tree.children` | Label of a node, and its ordered children. |
| `Tree.subtree? t p` | The subtree `t_v` rooted at the node `v = p ∈ ℕ*` (or `none` if `p` is not a node). |
| `Tree.replace t p s` | Plugging a tree into `context(t, p)`, i.e. replacing the hole `p` by `s`. |
| `Tree.weight`, `Tree.weightList` | Helpers for `size` only. |
| `PLabel` | The label set `Σ ⊎ N ⊎ T` of tree patterns (labels, node variables, tree variables). |
| `Pattern`, `Pattern.WellFormed` | A tree pattern: a `Σ ⊎ N ⊎ T`-labelled tree whose `T`-labelled nodes are leaves. |
| `IsMatch σ t ν` | A match `μ` of `σ` in `t` with root `ν`, conditions 1–4 of Section 2 (injectivity included, see below). |
| `SameContext t t⋆ ν` | Condition 1 of the semantics of transformations: `context(t, ν)` and `context(t⋆, ν⋆)` are isomorphic, with `ν = ν⋆`. |
| `Transformation`, `Transformation.WellFormed` | A tree pattern transformation `ρ : σ ⇝ σ⋆`: two tree patterns (body, head) such that all variables of `σ⋆` occur in `σ`. |
| `Transforms ρ t t⋆` | `t ⇝_ρ t⋆` (`t⋆ ∈ ρ(t)`): matches of body and head with the same root, isomorphic contexts, and conditions 2(i) and 2(ii). |
| `ExplainsIn Γ s t t⋆` | `t ⇝^s_Γ t⋆`: `t` can be transformed into `t⋆` with transformations from `Γ` in at most `s` steps. |
| `Instance` | Input of LearningTreeTransformations: pairs `(t₁,t₁⋆),…,(tₙ,tₙ⋆)` of labelled ordered trees (`s` and `r` are fixed and so are not part of the input). |
| `numSteps = 3`, `numTransformations = 2` | The fixed values `s = 3` and `r = 2` of Theorem 4.2. |
| `IsYes` | Decision version (footnote 2): is there a set `Γ` of at most `r` tree pattern transformations with `tᵢ ⇝^s_Γ tᵢ⋆` for all `i`? |
| `size` | Size of the input (see below). |

## Modeling choices

1. **Label alphabet.** The paper leaves `Σ` unspecified. We take `Σ = ℕ`, for the input
   trees, for the labels in transformations, and for intermediate trees. So transformations
   can use any natural number as a label, including labels that do not occur in the input
   (for example in an intermediate tree). The input is only the pairs of trees and Σ is not
   part of it. A label set fixed to the labels occurring in the input would be a different
   reading.
2. **Variables.** The sets `N` of node variables and `T` of tree variables are both taken
   as copies of ℕ (`PLabel.nvar x`, `PLabel.tvar X`). They are disjoint from each other and
   from `Σ` by construction. Any finite number of variables is available.
3. **Trees and isomorphism.** In the paper a tree is a prefix-closed `V ⊆ ℕ*`, which may
   have gaps among sibling indices. All notions the paper uses are invariant under
   isomorphism of ordered labelled trees: subtree isomorphism, context isomorphism, and
   matches that preserve the order of children. So we use the canonical gap-free
   representation, an inductive rose tree whose `j`-th child is at position `p ++ [j]`.
   Isomorphism of ordered labelled trees is then equality, and "same position" is
   equality of position words.
4. **Condition 4 of matches and tree variables.** Read literally, condition 4 ("if `v` has
   children `u₁<…<u_k` then `μ(v)` has exactly the children `μ(u₁)<…<μ(u_k)`") with `k = 0`
   would force every pattern leaf to be mapped to a leaf. That would make tree variables
   unable to capture subtrees, against their stated purpose ("tree variables to 'copy'
   subtrees", Example 1, Figure 1, Example 22). We therefore apply condition 4 to every node
   labelled by `Σ` or by a node variable, leaves included: such a leaf must be mapped to a
   leaf. We do not apply it to
   tree-variable nodes, which are leaves and may be mapped to any node; they stand for the
   whole subtree rooted there.
5. **Matches as position maps.** A match with root `ν` is modelled as the map `p ↦ ν ++ p`.
   Condition 4 forces the `j`-th child of a matched pattern node to the `j`-th child of its
   image, so every match with root `ν` is this map. It is injective, so the paper's
   injectivity requirement holds automatically. `IsMatch` requires every pattern node to have
   an image node and states conditions 1–3. "Same label" for node variables and "isomorphic
   subtrees" for tree variables become equality.
6. **Semantics of `ρ`.** `Transforms` requires that the body matches in `t` and the head
   matches in `t⋆` (both full matches, with conditions 1–4) at the same root `ν`. It also
   requires `SameContext t t⋆ ν`, which says `ν` is a node of both trees and `t⋆` equals `t`
   with the subtree at `ν` replaced by `t⋆_ν`. This is exactly the isomorphism of
   `context(t, ν)` and `context(t⋆, ν)`; the label of the hole is irrelevant. Finally it
   requires the cross conditions 2(i) and 2(ii) between body and head occurrences of the
   same variable.
7. **"At most s steps".** `ExplainsIn Γ s t t⋆` holds if there is a sequence
   `t = t₀ ⇝_{ρ₁} t₁ ⋯ ⇝_{ρ_k} t_k = t⋆` with `0 ≤ k ≤ s` and every `ρᵢ ∈ Γ`. Following the
   paper's "(at most) s steps", zero steps are allowed, so a pair with `t = t⋆` is always
   explained. The intermediate trees are arbitrary finite ℕ-labelled trees, with no size
   bound.
8. **The set Γ.** `Γ` is given as a list of length at most `r = 2`. A set of at most two
   transformations is the same as a list of length ≤ 2 up to order and repetition, and
   neither matters for the condition. Each element must be a well-formed transformation:
   tree variables only at leaves of body and head, and every variable of the head occurring
   in the body. This is part of the existential statement in `IsYes`, not a restriction on
   inputs.
9. **No input restriction.** The paper places no condition on the input pairs beyond their
   being labelled ordered trees, so every `Instance` is a legitimate input. There is no proof
   field and no extra condition in `IsYes`.
10. **Size.** `size` is the sum, over all pairs, of `1 + ‖tᵢ‖ + ‖tᵢ⋆‖`. Here `‖t‖` counts each
    node of `t` as `1 +` the length of the binary representation of its label (`Nat.size`).
    This is the usual encoding length of a list of labelled trees, up to a constant factor:
    the number of nodes plus the bits of the labels. `s` and `r` are fixed, so they do not
    contribute.
