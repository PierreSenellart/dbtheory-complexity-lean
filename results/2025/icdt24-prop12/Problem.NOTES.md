# Notes on `Problem.lean`

Problem formalised: the decision problem of **Proposition 12** of *Learning Tree
Pattern Transformations* (full version, Section 4, "Algorithmic properties"):

> Given a tree pattern transformation ρ : σ ⇝ σ⋆ with interval variables and trees
> t, t⋆, does ρ transform t into t⋆ (t ⇝ρ t⋆)?

The definitions used are those of Section 2 ("Trees and tree patterns", "Tree pattern
transformations") and Section 4 ("Tree pattern with interval variables", conditions
(iv) and (v), "defined analogously to tree pattern transformations"). Conditions (iv)
and (v) appear only in the full version; the full version is used.

## Correspondence between the definitions and the paper

| Lean | Paper |
|---|---|
| `OTree α` | Σ-labelled ordered tree (prefix-closed V ⊆ ℕ* with labelling ℓ), up to isomorphism: a node with a label and the ordered list of its children. |
| `OTree.subtreeAt t v` | the subtree t_v rooted at node v; nodes are Dewey addresses (lists of child indices) |
| `OTree.replaceAt t v s` | plugging s into context(t, v) |
| `OTree.labels`, `OTree.subtrees`, `OTree.LeavesOnly` | auxiliary: labels occurring in a tree; "nodes with such labels must be leaves" |
| `PLabel` | Σ ⊎ N ⊎ T ⊎ I (labels, node variables, tree variables, interval variables) |
| `Pattern`, `Pattern.WellFormed` | tree pattern with interval variables: a Σ⊎N⊎T⊎I-labelled tree whose T- and I-labelled nodes are leaves |
| `Valuation` | what a match assigns to variables: a label per node variable, a subtree (up to isomorphism) per tree variable, a sequence of subtrees per interval variable |
| `Matches`, `MatchesSeq` | a match µ of a pattern with interval variables (conditions 1–4 of Section 2 and (iv), (v) of Section 4), consistent with a valuation |
| `MatchesWithRoot θ σ t v` | a match of σ into t with root v |
| `Transforms σ σ⋆ t t⋆` | t ⇝ρ t⋆ (conditions 1 and 2(i),(ii) of Section 2, extended to interval variables) |
| `Instance` | the input: body σ, head σ⋆, source t, target t⋆ |
| `size` | textbook size of the input |
| `IsYes` | ρ : σ ⇝ σ⋆ is a tree pattern transformation with interval variables and t ⇝ρ t⋆ |

## Modelling choices

1. **Alphabets.** The label alphabet Σ and the sets N, T, I of variables are taken to
   be ℕ (four disjoint copies, via the constructors of `PLabel`). The paper fixes no
   alphabet; Σ and variable names only matter up to renaming, and N, T, I, Σ are
   disjoint (⊎) as in the paper.

2. **Trees up to isomorphism.** Trees are the inductive type `OTree`, i.e. ordered
   trees up to isomorphism. Every comparison "isomorphic subtrees / contexts" of the
   paper becomes an equality. In the paper V ⊆ ℕ* need not be closed under left
   siblings; only the order of children matters for isomorphism, so the Dewey
   addresses here are those of the canonical representative (children numbered
   0, 1, …). "ν and ν⋆ have the same positions" is read in this canonical numbering.

3. **Matches as a structural predicate with a valuation.** The paper defines a match as
   a map µ : V_σ → 2^{V_t}. `Matches`/`MatchesSeq` describe the same objects
   recursively:
   - a Σ-labelled node with label a matches a node labelled a (condition 1);
   - a node labelled with node variable x matches a node labelled `θ.nodeVal x`
     (condition 2: all nodes labelled x get the same label);
   - a tree-variable leaf X matches the subtree `θ.treeVal X` (condition 3);
   - the children u₁ < … < u_k of a pattern node are matched onto the full children
     sequence of the image node, in order: an interval-variable leaf Z captures a
     possibly empty contiguous block of children with subtree sequence `θ.intVal Z`
     (conditions (iv), (v): same length and isomorphic subtree sequences), any other
     node captures exactly one child (singleton image, condition (2) of Section 4).
   Condition 4 ("µ(v) has exactly the children µ(u₁) < … < µ(u_k)") is read, for
   interval-variable children whose image is a set of nodes, as: the children of
   µ(v) are exactly the concatenation of the images µ(u₁), …, µ(u_k), in this order.
   This is the reading needed by Examples 10, 11, 13, 15 and 16 of the paper.
   Disjointness of images (condition (1) of Section 4, injectivity in Section 2)
   holds automatically in this recursive description. Existence of a valuation θ
   for which the recursive predicate holds is equivalent to existence of a match µ.

4. **One valuation for body and head.** In `Transforms`, the body match and the head
   match use the same valuation θ. This expresses condition 2 of the semantics
   (shared node variables give equal labels, shared tree variables isomorphic subtrees)
   and its analogue for interval variables (shared interval variables give subtree
   sequences of equal length that are pairwise isomorphic), which is how we read
   "defined analogously". Since every head variable must occur in the body, the
   values of θ on variables not occurring in either pattern are irrelevant.

5. **Match "with root ν".** A match of σ has root ν when the root of σ is mapped to
   {ν}. If the root of σ (or σ⋆) is itself an interval-variable leaf Z (which the
   syntax allows: such a single node is a leaf), it must then be mapped to the
   one-element interval {ν}; since an interval is a sequence of children of some node,
   ν may not be the root of the tree. The paper does not discuss this corner case.

6. **Contexts.** Condition 1 (context(t, ν) and context(t⋆, ν⋆) isomorphic, ν and ν⋆
   at the same position) is expressed as: ν⋆ = ν, ν is a node of both t and t⋆, and
   t⋆ equals t with the subtree at ν replaced by t⋆_ν.

7. **Well-formedness conditions are in `IsYes`, not in `Instance`.** `Instance` is
   plain data (two `PLabel`-trees and two ℕ-trees). The paper's syntactic
   restrictions – T- and I-labelled nodes are leaves (in σ and σ⋆), and all variables
   occurring in σ⋆ also occur in σ – are conjuncts of `IsYes`; inputs violating them
   are no-instances. A variable is identified with its kind and name (e.g.
   `nodeVar 3` and `treeVar 3` are different variables).

8. **Size.** `size` is the total number of nodes of σ, σ⋆, t, t⋆, plus, for every
   node, the binary length (`Nat.size`) of the number that is its label or variable
   name. Numbers are counted in binary because the paper gives no unary encoding.

9. **Nothing about complexity** is stated; only the problem is defined.
