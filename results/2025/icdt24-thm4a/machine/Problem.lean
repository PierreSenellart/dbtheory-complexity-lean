import Mathlib

/-!
# LearningTreeTransformations with the number of steps fixed to `s = 1`

Decision version ("Is there such a set Γ?") of the problem LearningTreeTransformations of
Neider, Sabellek, Schmidt, Vehlken and Zeume, "Learning Tree Pattern Transformations",
restricted to `s = 1` (Theorem 4, item 1).

Input: pairs `(t₁, t₁⋆), …, (tₙ, tₙ⋆)` of ordered, labelled trees, and `r ∈ ℕ`.
Question: is there a set `Γ` of at most `r` tree pattern transformations such that
`tᵢ ⇝^1_Γ tᵢ⋆` for all `i`, i.e. each `tᵢ` can be transformed into `tᵢ⋆` with transformations
from `Γ` in at most one step?
-/

namespace Problem

/-- Ordered, labelled (finite, unranked) trees with labels in `α`: a node carries a label and
the ordered list of its children. Two such trees are equal exactly when they are isomorphic as
ordered labelled trees. -/
inductive OTree (α : Type) where
  | node : α → List (OTree α) → OTree α

namespace OTree

variable {α : Type}

/-- The subtree `t_v` of `t` rooted at the node at position `v ∈ ℕ*` (the `i`-th child of a
node being at the position extended by `i`, counting from `0`); `none` if `v` is not a node
of `t`. -/
def subtree? : OTree α → List ℕ → Option (OTree α)
  | t, [] => some t
  | node _ cs, i :: p => (cs[i]?).bind (fun c => subtree? c p)

/-- Plugging the tree `u` into the context `context(t, v)`: the subtree of `t` at position `v`
is replaced by `u` (unchanged if `v` is not a node of `t`). -/
def replaceAt : OTree α → List ℕ → OTree α → OTree α
  | _, [], u => u
  | node a cs, i :: p, u => node a (cs.modify i (fun c => replaceAt c p u))

/-- The list of the labels of all nodes of a tree. -/
def labels : OTree α → List α
  | node a cs => a :: (cs.map labels).flatten

/-- Size of a tree with natural-number labels: each node counts `1` plus the length of the
binary representation of its label. -/
def size : OTree ℕ → ℕ
  | node a cs => 1 + Nat.size a + (cs.map size).sum

end OTree

/-- Labels of tree pattern nodes: `Σ ⊎ N ⊎ T`, where the alphabet `Σ`, the node variables `N`
and the tree variables `T` are each represented by `ℕ`. -/
inductive PLabel where
  /-- a label `a ∈ Σ` -/
  | sym : ℕ → PLabel
  /-- a node variable `x ∈ N` -/
  | nvar : ℕ → PLabel
  /-- a tree variable `X ∈ T` -/
  | tvar : ℕ → PLabel

/-- Whether a pattern label is a (node or tree) variable. -/
def PLabel.IsVar : PLabel → Prop
  | .sym _ => False
  | .nvar _ => True
  | .tvar _ => True

/-- A `Σ ⊎ N ⊎ T`-labelled ordered tree (candidate tree pattern). -/
abbrev Pattern := OTree PLabel

/-- A tree pattern: a `Σ ⊎ N ⊎ T`-labelled tree in which `T`-labelled nodes are leaves. -/
inductive IsTreePattern : Pattern → Prop
  | sym (a : ℕ) (cs : List Pattern) :
      (∀ c ∈ cs, IsTreePattern c) → IsTreePattern (.node (.sym a) cs)
  | nvar (x : ℕ) (cs : List Pattern) :
      (∀ c ∈ cs, IsTreePattern c) → IsTreePattern (.node (.nvar x) cs)
  | tvar (X : ℕ) : IsTreePattern (.node (.tvar X) [])

/-- An assignment of a label to each node variable and of a tree to each tree variable. -/
structure Valuation where
  node : ℕ → ℕ
  tree : ℕ → OTree ℕ

/-- The tree obtained from a pattern by replacing each node variable `x` by the label
`β.node x` (keeping the node and its children) and each tree-variable leaf `X` by the tree
`β.tree X`. -/
def Pattern.inst (β : Valuation) : Pattern → OTree ℕ
  | .node (.sym a) cs => .node a (cs.map (Pattern.inst β))
  | .node (.nvar x) cs => .node (β.node x) (cs.map (Pattern.inst β))
  | .node (.tvar X) _ => β.tree X

/-- A match of the tree pattern `σ` in the tree `t` with root `v` and variable values `β`:
the subtree `t_v` is `σ` instantiated by `β`. Equivalently, the map sending the node at
position `w` of `σ` to the node at position `v w` of `t` is an injective mapping of the nodes
of `σ` to the nodes of `t` such that (1) `Σ`-labels are preserved, (2) all nodes labelled with
the node variable `x` are mapped to nodes labelled `β.node x`, (3) all leaves labelled with the
tree variable `X` are mapped to nodes whose subtree is (isomorphic to) `β.tree X`, and (4) a
node of `σ` that is not labelled by a tree variable, with children `u₁ < … < u_k`, is mapped to
a node with exactly the children `μ(u₁) < … < μ(u_k)`. -/
def IsMatch (σ : Pattern) (t : OTree ℕ) (v : List ℕ) (β : Valuation) : Prop :=
  t.subtree? v = some (σ.inst β)

/-- A tree pattern transformation `ρ : σ ⇝ σ⋆` (body `σ`, head `σ⋆`). -/
structure Transformation where
  body : Pattern
  head : Pattern

/-- Syntactic validity of a tree pattern transformation: body and head are tree patterns, and
every variable occurring in the head also occurs in the body. -/
def Transformation.IsValid (ρ : Transformation) : Prop :=
  IsTreePattern ρ.body ∧ IsTreePattern ρ.head ∧
    ∀ l ∈ ρ.head.labels, l.IsVar → l ∈ ρ.body.labels

/-- `t ⇝ρ t⋆`: there are a match of the body `σ` in `t` with root `v` and a match of the head
`σ⋆` in `t⋆` with root `v⋆ = v` such that
1. the contexts `context(t, v)` and `context(t⋆, v)` coincide, i.e. `t⋆` is `t` with the subtree
   at `v` replaced by `t⋆_v`;
2. (i) a node variable occurring in both `σ` and `σ⋆` gets the same label in both matches, and
   (ii) a tree variable occurring in both `σ` and `σ⋆` gets isomorphic subtrees in both
   matches. -/
def Transforms (ρ : Transformation) (t t' : OTree ℕ) : Prop :=
  ∃ (v : List ℕ) (β β' : Valuation),
    IsMatch ρ.body t v β ∧
    IsMatch ρ.head t' v β' ∧
    t' = t.replaceAt v (ρ.head.inst β') ∧
    (∀ x, PLabel.nvar x ∈ ρ.body.labels → PLabel.nvar x ∈ ρ.head.labels →
      β.node x = β'.node x) ∧
    (∀ X, PLabel.tvar X ∈ ρ.body.labels → PLabel.tvar X ∈ ρ.head.labels →
      β.tree X = β'.tree X)

/-- One step with a transformation from `Γ`. -/
def Step (Γ : List Transformation) (t t' : OTree ℕ) : Prop :=
  ∃ ρ ∈ Γ, Transforms ρ t t'

/-- `t` can be transformed into `t'` with transformations from `Γ` in exactly `k` steps. -/
def StepsExactly (Γ : List Transformation) : ℕ → OTree ℕ → OTree ℕ → Prop
  | 0, t, t' => t = t'
  | k + 1, t, t' => ∃ t'', Step Γ t t'' ∧ StepsExactly Γ k t'' t'

/-- `t ⇝^s_Γ t'`: `t` can be transformed into `t'` with transformations from `Γ` in at most
`s` steps. -/
def Explains (Γ : List Transformation) (s : ℕ) (t t' : OTree ℕ) : Prop :=
  ∃ k ≤ s, StepsExactly Γ k t t'

/-- The fixed number of steps. -/
def s : ℕ := 1

/-- An instance: the example pairs `(tᵢ, tᵢ⋆)` (labels from `Σ = ℕ`) and the bound `r`. -/
structure Instance where
  pairs : List (OTree ℕ × OTree ℕ)
  r : ℕ

/-- Size of an instance: the sizes of all trees (nodes plus binary lengths of labels) plus the
binary length of `r`. -/
def size (I : Instance) : ℕ :=
  (I.pairs.map (fun p => p.1.size + p.2.size)).sum + Nat.size I.r

/-- Yes-instances: there is a set `Γ` (given as a list) of at most `r` tree pattern
transformations explaining every pair `(tᵢ, tᵢ⋆)` in at most `s = 1` steps. -/
def IsYes (I : Instance) : Prop :=
  ∃ Γ : List Transformation,
    Γ.length ≤ I.r ∧
    (∀ ρ ∈ Γ, ρ.IsValid) ∧
    ∀ p ∈ I.pairs, Explains Γ s p.1 p.2

end Problem
