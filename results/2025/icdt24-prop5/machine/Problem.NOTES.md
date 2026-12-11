# Notes on `Problem.lean`

Paper: D. Neider, L. Sabellek, J. Schmidt, F. Vehlken, T. Zeume, *Learning Tree Pattern
Transformations* (ICDT 2024). Formalized problem: the decision version (footnote 2: "Is there
such a set Γ?") of **LearningTreeTransformations** (Section 3), restricted as in
Proposition 5: `s = 1` is fixed, and every tree of an instance is a binary tree with labels
from a binary alphabet.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `OTree α` | Σ-labelled ordered tree (Section 2, "Trees and tree patterns"): a prefix-closed `V ⊆ ℕ*` with labelling `ℓ : V → Σ`, children ordered by the order on ℕ. Represented as a rose tree (root label + ordered list of child subtrees). |
| `OTree.label`, `OTree.children`, `OTree.subtrees`, `OTree.labels` | Root label, ordered children, the subtrees `t_v` for all nodes `v`, the labels of all nodes. |
| `OTree.numNodes` | Number of nodes `|V|` (used only in `size`). |
| `OTree.IsBinary` | "binary tree" (Proposition 5): every node has at most two children. |
| `OTree.SameContext t t' u u'` | Condition 1 of the semantics of transformations: `t_ν = u`, `t⋆_{ν⋆} = u'`, `ν` and `ν⋆` have the same position, and `context(t, ν) ≅ context(t⋆, ν⋆)` (a context is a tree with a hole, into which a tree is plugged). |
| `Sigma2` (= `Bool`) | The binary alphabet `Σ` of Proposition 5 (`{a, b}` in Appendix A.1). |
| `PLabel` | Pattern labels `Σ ⊎ N ⊎ T` (labels, node variables, tree variables). |
| `Pattern`, `IsTreePattern` | Tree pattern: a `Σ ⊎ N ⊎ T`-labelled tree whose `T`-labelled nodes are leaves. |
| `Valuation`, `instantiate` | Matches `μ` of a pattern into a tree (conditions 1–4 of Section 2), see below. |
| `Transformation`, `Transformation.Valid` | Tree pattern transformation `ρ : σ ⇝ σ⋆`: two tree patterns (body, head) such that every variable of the head occurs in the body. |
| `Transforms ρ t t'` | `t ⇝_ρ t⋆` (semantics of tree pattern transformations, conditions 1 and 2). |
| `ExplainsIn Γ s t t'` | `t ⇝^s_Γ t⋆`: `t` can be transformed into `t⋆` with transformations from `Γ` in at most `s` steps. |
| `s` | The fixed number of steps, `s = 1`. |
| `Instance` | Input of LearningTreeTransformations: the pairs `(t₁, t₁⋆), …, (tₙ, tₙ⋆)` and `r`. `s` is not part of the input since it is fixed to 1. |
| `size` | Total number of nodes of all trees plus the bit length of `r`. |
| `IsYes` | "Is there a set Γ of at most r tree pattern transformations that explains all pairs (tᵢ, tᵢ⋆) in at most s steps?", together with the input restriction that all trees are binary. |

## Modeling choices

1. **Trees up to isomorphism.** The paper defines trees as prefix-closed sets of positions
   `V ⊆ ℕ*`. Ordered trees are represented as rose trees (`OTree`), so equality of `OTree`s
   is isomorphism of ordered labelled trees. This is what the paper uses in the matching
   conditions ("subtrees … are isomorphic") and when it compares a result to a target tree.
   Trees are nonempty.

2. **Matches as valuations.** A match `μ` of `σ` into `t` maps the root of `σ` to some node `ν`.
   Condition 4 (number and order of children preserved) is applied to every pattern node that is
   not labelled by a tree variable, including leaves (k = 0): such a leaf matches only a leaf.
   A tree-variable leaf matches an arbitrary node and captures the subtree rooted there.
   This is the reading used in the paper's examples (Example 1, Figure 1: tree variables capture
   whole subtrees). It is also the reading under which the covered subtree `t_ν` is determined
   by the match ("manipulating the 'covered' subtree as indicated by the head").
   With this reading, `μ` is determined by `ν` and is automatically injective.
   Conditions 1–3 (labels, node variables, tree variables used consistently) then say exactly
   that there is a valuation `θ` (a label for every node variable, a tree for every tree
   variable) with `instantiate θ σ = t_ν`. The definition uses this valuation form.
   Under these conditions, a tree variable's value is the subtree at the matched node, and
   the children of a tree-variable node are ignored by `instantiate`; `IsTreePattern` requires
   such nodes to be leaves anyway.

3. **One valuation for body and head.** Condition 2 of the semantics requires the body and
   head matches to agree on the variables they share. Every head variable occurs in the body
   (`Transformation.Valid`), so this is the same as using one valuation `θ` for both patterns.
   `Transforms ρ t t⋆` therefore says: there are `θ` and a single one-hole context `C` with
   `t = C[σθ]` and `t⋆ = C[σ⋆θ]` (`SameContext`).

4. **Variable sets.** Node variables `N` and tree variables `T` are two disjoint copies of `ℕ`.
   The paper leaves them unspecified; they only need to be unbounded.

5. **Alphabet.** The binary alphabet is `Bool`, and it is part of the instance's type. The
   patterns' Σ-labels range over the same alphabet. The paper does not say whether the
   transformations may use labels that are not in the instance alphabet. With `s = 1` this
   makes no difference: a body that contains such a label matches nothing, and a head that
   contains one can never produce a target tree.

6. **Binary trees.** "Binary tree" means every node has at most two children. The paper's
   constructions use full binary trees and single nodes, which are covered. This restriction
   is an input condition. Following the instructions, it is not built into `Instance`: it is
   the first conjunct of `IsYes`, so an input that contains a non-binary tree is a no-instance.

7. **"At most s steps".** `ExplainsIn Γ s` follows the problem statement: zero steps count
   (`t = t⋆`), as do up to `s` applications of transformations from `Γ`.
   `ExplainsIn` is defined for every `s`; the problem uses `s = 1`.

8. **The set Γ.** Γ is a `Set Transformation` with `Γ.encard ≤ r`, i.e. a set of at most `r`
   transformations. Every element must be a syntactically valid transformation
   (`Transformation.Valid`). Transformation names `ρ` carry no meaning and are not modeled.

9. **Examples as a list.** The pairs are given as a list `(t₁, t₁⋆), …, (tₙ, tₙ⋆)`, as in the
   paper's "Input" line, so repetitions are allowed.

10. **Size.** `size` is the total number of nodes in all source and target trees (one bit-sized
    label per node; the number `n` of pairs is bounded by this sum) plus `Nat.size r`, the
    length of the binary representation of `r`. The paper says nothing about the encoding of
    `r`, so it is taken in binary.
