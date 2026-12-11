# Notes on `Problem.lean`

The problem formalized here is the decision version ("Is there such a set Γ?", footnote 2) of
**LearningTreeTransformations** (Section 3 of Neider, Sabellek, Schmidt, Vehlken, Zeume,
*Learning Tree Pattern Transformations*), with the number of steps fixed to `s = 1`
(Theorem 4, item 1). The input is the list of example pairs and the number `r`.

## Definitions and the paper's definitions they formalize

| Lean | Paper |
|---|---|
| `OTree α` | "Σ-labelled (ordered) tree": a prefix-closed `V ⊆ ℕ*` with `ℓ : V → Σ`, children ordered by the order on ℕ (Section 2, "Trees and tree patterns"). |
| `OTree.subtree? t v` | the subtree `t_v` rooted at node `v`. |
| `OTree.replaceAt t v u` | plugging a tree `u` into the context `context(t, v)`. |
| `OTree.labels` | auxiliary: the labels occurring in a tree (used for "variable occurs in a pattern"). |
| `OTree.size` | auxiliary for `size`. |
| `PLabel` | the label set `Σ ⊎ N ⊎ T` of tree patterns (labels, node variables, tree variables). |
| `PLabel.IsVar` | auxiliary: the label is in `N ⊎ T`. |
| `Pattern`, `IsTreePattern` | "A tree pattern σ is a Σ ⊎ N ⊎ T-labelled tree, where T-labelled nodes must be leaves." |
| `Valuation`, `Pattern.inst` | auxiliary: values of the node and tree variables, and the tree a pattern describes under these values. |
| `IsMatch σ t v β` | a match `µ` of `σ` in `t` with root `v` (conditions 1–4 of the definition of a match; see the choices below). |
| `Transformation`, `Transformation.IsValid` | "A tree pattern transformation ρ : σ ⇝ σ⋆ consists of two tree patterns σ and σ⋆ such that all variables occurring in σ⋆ also occur in σ." |
| `Transforms ρ t t'` | `t ⇝ρ t⋆` (conditions 1 and 2(i), 2(ii) of the semantics of tree pattern transformations). |
| `Step`, `StepsExactly`, `Explains Γ s t t'` | `t ⇝^s_Γ t⋆`: "t can be transformed into t⋆ with transformations from Γ in (at most) s steps". |
| `s` | the fixed value `s ≝ 1` of Theorem 4, item 1. |
| `Instance` | Input: pairs `(t₁, t₁⋆), …, (tₙ, tₙ⋆)` of ordered labelled trees, and `r ∈ ℕ` (`s` is fixed, so it is not part of the input). |
| `size` | instance size (see below). |
| `IsYes` | "Is there a set Γ of at most r tree pattern transformations such that `tᵢ ⇝^s_Γ tᵢ⋆` for all i?", with `s = 1`. |

## Modeling choices

1. **Trees.** Trees are finite ordered labelled rose trees (`OTree`). The paper defines trees as
   prefix-closed sets `V ⊆ ℕ*` with a labelling, and compares (sub)trees and contexts up to
   isomorphism. A rose tree is exactly an isomorphism class of such ordered labelled trees, so
   "isomorphic" becomes equality. Positions are the canonical ones (`i`-th child, counting
   from 0); the paper's appendix uses these positions as well.
2. **Alphabet and variables.** The label alphabet `Σ` is `ℕ`. Each instance uses only finitely
   many labels. The node variables `N` and the tree variables `T` are two disjoint copies of `ℕ`
   (constructors `nvar`, `tvar`), so the supply of variables is unbounded. Patterns may also use
   labels of `Σ` that occur in no input tree.
3. **Condition 4 of a match and tree-variable leaves.** Read literally, condition 4 ("if v has
   children u₁ < … < u_k then µ(v) has exactly the children µ(u₁) < … < µ(u_k)") would force
   *every* leaf of a pattern onto a leaf. That reading conflicts with the paper's use of tree
   variables to "copy subtrees": in Example 1, `Y₁` captures the non-leaf subtree `b(d, e)`.
   We follow the paper's intended meaning. Condition 4 applies to all nodes that are labelled
   by `Σ` or by a node variable, so such leaves are mapped to leaves (as Claim 28(b)(i) of the
   appendix states). A tree-variable leaf may be mapped to any node, and it captures the whole
   subtree there.

   Under this reading, a match with root `v` is the map from position `w` of `σ` to position
   `v w` of `t`. Injectivity then holds automatically. Such a match exists exactly when there
   is a `Valuation β` with `t_v = σ.inst β`, where `β.node x` is the common label of the images
   of the `x`-nodes (condition 2) and `β.tree X` is the common subtree at the images of the
   `X`-leaves (condition 3). `IsMatch` is defined this way.
4. **Semantics of `t ⇝ρ t⋆`.** `Transforms` follows the paper's definition directly:
   - there is a match of the body in `t` with root `v` and a match of the head in `t⋆` with
     root `v⋆`;
   - the contexts are isomorphic. This forces `v⋆ = v` (the paper notes "ν and ν⋆ have the
     same positions"), and it is expressed as `t⋆ = t.replaceAt v (t⋆_v)`;
   - the two matches agree on every node variable (same label) and every tree variable
     (isomorphic, i.e. equal, subtree) that occurs in both body and head.
5. **"At most s steps".** The paper writes "in at most s steps" and "(at most) s steps", so
   `Explains Γ s t t'` means some `k ≤ s` steps. With `s = 1`, a pair is therefore explained
   if `t = t⋆` (zero steps) or if some `ρ ∈ Γ` gives `t ⇝ρ t⋆`.
6. **The set Γ.** Γ is represented by a `List Transformation` of length `≤ r`. A finite set of
   at most `r` transformations exists exactly when such a list exists (duplicates are
   harmless). Every element must be a syntactically valid tree pattern transformation
   (`IsValid`). This validity is a condition on the witness, not on the input.
7. **Input restrictions.** The paper puts no conditions on the input beyond its being a list of
   pairs of trees and a natural number. `Instance` carries only data (no proof fields), and
   `IsYes` contains no input-validity condition. The list of pairs may be empty; that instance
   is trivially a yes-instance.
8. **Size.** `size` sums, over all trees of all pairs, the number of nodes plus the length of
   the binary representation (`Nat.size`) of each node label, and adds the binary length of
   `r`. The paper does not specify an encoding; this is the standard measure (number of nodes
   with binary-encoded labels, and `r` in binary).
9. **Fixed parameter.** `s = 1` is the fixed constant `Problem.s` and is not part of the
   instance.
