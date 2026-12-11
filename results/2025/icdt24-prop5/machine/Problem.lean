import Mathlib

/-!
# LearningTreeTransformations (decision version, `s = 1`, binary trees, binary alphabet)

Neider, Sabellek, Schmidt, Vehlken, Zeume, *Learning Tree Pattern Transformations*.

Problem (Section 3 of the paper, decision version of footnote 2):
given pairs `(t₁, t₁⋆), …, (tₙ, tₙ⋆)` of ordered, labelled trees and `r ∈ ℕ`, is there a
set `Γ` of at most `r` tree pattern transformations such that `tᵢ ⇝^s_Γ tᵢ⋆` for all `i`?
Here the number of steps is fixed to `s = 1`, and all trees of the instance are binary trees
whose labels come from the binary alphabet `Σ = Bool`.
-/

namespace Problem

/-! ## Ordered labelled trees -/

/-- A finite, ordered, `α`-labelled tree: a root label together with the ordered list of the
subtrees rooted at the children of the root. Two such trees are equal exactly when they are
isomorphic as ordered labelled trees in the sense of the paper (prefix-closed sets of positions
`V ⊆ ℕ*` with a labelling `V → α`, children ordered by the natural order on `ℕ`). -/
inductive OTree (α : Type) where
  | node : α → List (OTree α) → OTree α

namespace OTree

variable {α : Type}

/-- The label of the root. -/
def label : OTree α → α
  | node a _ => a

/-- The ordered list of children (as subtrees). -/
def children : OTree α → List (OTree α)
  | node _ cs => cs

mutual
/-- Number of nodes of a tree. -/
def numNodes : OTree α → ℕ
  | node _ cs => 1 + numNodesList cs

/-- Total number of nodes of a list of trees. -/
def numNodesList : List (OTree α) → ℕ
  | [] => 0
  | t :: ts => numNodes t + numNodesList ts
end

mutual
/-- The list of all subtrees `t_v` of `t`, one for each node `v` of `t` (including the root). -/
def subtrees : OTree α → List (OTree α)
  | node a cs => node a cs :: subtreesList cs

/-- The subtrees of all trees of a list. -/
def subtreesList : List (OTree α) → List (OTree α)
  | [] => []
  | t :: ts => subtrees t ++ subtreesList ts
end

/-- The labels of all nodes of `t`. -/
def labels (t : OTree α) : List α := (subtrees t).map label

/-- `t` is a binary tree: every node has at most two children. -/
def IsBinary (t : OTree α) : Prop := ∀ u ∈ subtrees t, u.children.length ≤ 2

/-- `SameContext t t' u u'`: there is a single position `ν` (a node of both `t` and `t'`)
such that `t_ν = u`, `t'_ν = u'`, and the contexts `context(t, ν)` and `context(t', ν)` are
isomorphic, i.e. `t` and `t'` coincide everywhere except on the subtrees rooted at `ν`.
Equivalently, `t = C[u]` and `t' = C[u']` for one and the same one-hole context `C`. -/
inductive SameContext : OTree α → OTree α → OTree α → OTree α → Prop
  /-- The hole is the root. -/
  | here (u u' : OTree α) : SameContext u u' u u'
  /-- The hole lies in the subtree of a child of the root; the root label and all other
  children (on both sides, in the same order) are identical. -/
  | child (a : α) (ls rs : List (OTree α)) (c c' u u' : OTree α) :
      SameContext c c' u u' →
      SameContext (node a (ls ++ c :: rs)) (node a (ls ++ c' :: rs)) u u'

end OTree

open OTree

/-! ## Tree patterns and tree pattern transformations -/

/-- The alphabet `Σ` of labels: a binary alphabet. -/
abbrev Sigma2 : Type := Bool

/-- Labels of tree patterns: `Σ ⊎ N ⊎ T`, where the node variables `N` and the tree variables
`T` are both (disjoint copies of) `ℕ`. -/
inductive PLabel where
  /-- A label from `Σ`. -/
  | sym : Sigma2 → PLabel
  /-- A node variable `x ∈ N`. -/
  | nvar : ℕ → PLabel
  /-- A tree variable `X ∈ T`. -/
  | tvar : ℕ → PLabel

/-- A labelled tree over `Σ` (the trees of instances and the intermediate trees). -/
abbrev STree : Type := OTree Sigma2

/-- A tree pattern: a `Σ ⊎ N ⊎ T`-labelled ordered tree (see `IsTreePattern` for the condition
that tree-variable nodes are leaves). -/
abbrev Pattern : Type := OTree PLabel

/-- A tree pattern is well formed if every `T`-labelled node is a leaf. -/
def IsTreePattern (σ : Pattern) : Prop :=
  ∀ u ∈ subtrees σ, ∀ X : ℕ, u.label = PLabel.tvar X → u.children = []

/-- A valuation of the variables: a label of `Σ` for every node variable and a tree over `Σ`
for every tree variable. -/
structure Valuation where
  /-- Value (label) of each node variable. -/
  nv : ℕ → Sigma2
  /-- Value (subtree) of each tree variable. -/
  tv : ℕ → STree

mutual
/-- `instantiate θ σ` is the tree obtained from the pattern `σ` by replacing each node labelled
with a node variable `x` by a node with the same children labelled `θ.nv x`, and each
(leaf) node labelled with a tree variable `X` by the tree `θ.tv X`.

A match `μ` of `σ` into a tree `t` with root `ν` in the sense of the paper (injective, labels
preserved, node and tree variables used consistently, number and order of children preserved
at every node that is not labelled by a tree variable) exists if and only if
`instantiate θ σ = t_ν` for some valuation `θ`; the valuation records the label of `μ(u)` for
the nodes `u` labelled by node variables and the subtree `t_{μ(u)}` for the nodes `u`
labelled by tree variables. -/
def instantiate (θ : Valuation) : Pattern → STree
  | .node (.sym a) cs => .node a (instantiateList θ cs)
  | .node (.nvar x) cs => .node (θ.nv x) (instantiateList θ cs)
  | .node (.tvar X) _ => θ.tv X

/-- `instantiate` applied to every pattern of a list. -/
def instantiateList (θ : Valuation) : List Pattern → List STree
  | [] => []
  | σ :: σs => instantiate θ σ :: instantiateList θ σs
end

/-- A tree pattern transformation `ρ : σ ⇝ σ⋆` with body `σ` and head `σ⋆`. -/
structure Transformation where
  /-- The body `σ`. -/
  body : Pattern
  /-- The head `σ⋆`. -/
  head : Pattern

/-- Syntactic validity of a transformation: body and head are tree patterns, and every
(node or tree) variable occurring in the head also occurs in the body. -/
def Transformation.Valid (ρ : Transformation) : Prop :=
  IsTreePattern ρ.body ∧ IsTreePattern ρ.head ∧
  (∀ x : ℕ, PLabel.nvar x ∈ labels ρ.head → PLabel.nvar x ∈ labels ρ.body) ∧
  (∀ X : ℕ, PLabel.tvar X ∈ labels ρ.head → PLabel.tvar X ∈ labels ρ.body)

/-- `t ⇝_ρ t⋆`: there are a match of the body `σ` into `t` with root `ν` and a match of the
head `σ⋆` into `t⋆` with root `ν⋆` such that `ν` and `ν⋆` are at the same position, the contexts
`context(t, ν)` and `context(t⋆, ν⋆)` are isomorphic, and the variables shared by body and
head are mapped consistently (same labels for node variables, isomorphic subtrees for tree
variables). Since all variables of the head occur in the body, this is expressed by a single
valuation `θ` of the variables. -/
def Transforms (ρ : Transformation) (t t' : STree) : Prop :=
  ∃ θ : Valuation, SameContext t t' (instantiate θ ρ.body) (instantiate θ ρ.head)

/-- `t ⇝^s_Γ t⋆`: `t` can be transformed into `t⋆` with transformations from `Γ` in at
most `s` steps. -/
def ExplainsIn (Γ : Set Transformation) : ℕ → STree → STree → Prop
  | 0, t, t' => t = t'
  | s + 1, t, t' =>
      t = t' ∨ ∃ ρ ∈ Γ, ∃ t'' : STree, Transforms ρ t t'' ∧ ExplainsIn Γ s t'' t'

/-! ## The decision problem -/

/-- The number of steps, fixed to `s = 1`. -/
def s : ℕ := 1

/-- An instance: the list of example pairs `(tᵢ, tᵢ⋆)` (source tree, target tree), with
labels from the binary alphabet `Σ = Bool`, and the bound `r` on the number of
transformations. The number of steps is not part of the input; it is fixed to `s = 1`. -/
structure Instance where
  /-- The example pairs `(t₁, t₁⋆), …, (tₙ, tₙ⋆)`. -/
  pairs : List (STree × STree)
  /-- The maximal number `r` of transformations. -/
  r : ℕ

/-- Size of an instance: the total number of nodes of all trees of all example pairs
(each node carries one label from a binary alphabet), plus the length of the binary
representation of `r`. -/
def size (I : Instance) : ℕ :=
  (I.pairs.map fun p => numNodes p.1 + numNodes p.2).sum + Nat.size I.r

/-- Yes-instances: all trees of the instance are binary trees, and there is a set `Γ` of at
most `r` (syntactically valid) tree pattern transformations such that `tᵢ ⇝^1_Γ tᵢ⋆` for
every example pair `(tᵢ, tᵢ⋆)`. -/
def IsYes (I : Instance) : Prop :=
  (∀ p ∈ I.pairs, IsBinary p.1 ∧ IsBinary p.2) ∧
  ∃ Γ : Set Transformation,
    (∀ ρ ∈ Γ, ρ.Valid) ∧
    Γ.encard ≤ I.r ∧
    ∀ p ∈ I.pairs, ExplainsIn Γ s p.1 p.2

end Problem
