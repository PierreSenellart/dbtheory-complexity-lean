import Mathlib

/-!
# LearningTreeTransformations with `s = 3` and `r = 2` (decision version)

Neider, Sabellek, Schmidt, Vehlken, Zeume, *Learning Tree Pattern Transformations*,
Section 2 (trees, tree patterns, matches, tree pattern transformations) and Section 3
(problem `LearningTreeTransformations`, footnote 2 for the decision version).

Input: pairs `(t₁, t₁⋆), …, (tₙ, tₙ⋆)` of labelled, ordered trees.
Question: is there a set `Γ` of at most `r = 2` tree pattern transformations such that
`tᵢ ⇝^s_Γ tᵢ⋆` for all `i`, with `s = 3`, i.e. each `tᵢ` can be transformed into `tᵢ⋆`
with transformations from `Γ` in at most `3` steps?
-/

namespace Problem

/-- Finite, ordered, labelled trees: a node carries a label and the ordered list of its
children. The alphabet of labels `Σ` of input trees is `ℕ`. -/
inductive Tree (α : Type) where
  | node : α → List (Tree α) → Tree α

namespace Tree

variable {α : Type}

/-- Label of the root. -/
def label : Tree α → α
  | node a _ => a

/-- Ordered list of the children of the root. -/
def children : Tree α → List (Tree α)
  | node _ cs => cs

/-- The subtree rooted at a position. Positions are words over `ℕ` (as in the paper,
nodes are elements of `ℕ*`): `[]` is the root and `p ++ [j]` is the `j`-th child
(counted from `0`) of the node at `p`. Returns `none` if the position is not a node. -/
def subtree? : Tree α → List ℕ → Option (Tree α)
  | t, [] => some t
  | node _ cs, j :: p =>
    match cs[j]? with
    | some c => c.subtree? p
    | none => none

/-- Plug the tree `s` in place of the subtree rooted at position `p` (the tree is left
unchanged if `p` is not a node). -/
def replace : Tree α → List ℕ → Tree α → Tree α
  | _, [], s => s
  | node a cs, j :: p, s => node a (cs.modify j (fun c => c.replace p s))

mutual
/-- Weighted number of nodes: every node contributes `1 + w (its label)`. -/
def weight (w : α → ℕ) : Tree α → ℕ
  | node a cs => 1 + w a + weightList w cs
/-- Sum of `weight` over a list of trees. -/
def weightList (w : α → ℕ) : List (Tree α) → ℕ
  | [] => 0
  | c :: cs => weight w c + weightList w cs
end

end Tree

/-- Labels of tree pattern nodes: `Σ ⊎ N ⊎ T`, where `Σ = ℕ` are the labels, and the
node variables `N` and the tree variables `T` are both indexed by `ℕ`. -/
inductive PLabel where
  /-- a label from `Σ` -/
  | lab : ℕ → PLabel
  /-- a node variable from `N` -/
  | nvar : ℕ → PLabel
  /-- a tree variable from `T` -/
  | tvar : ℕ → PLabel

/-- A tree pattern: a `Σ ⊎ N ⊎ T`-labelled tree (the requirement that `T`-labelled
nodes are leaves is `Pattern.WellFormed`). -/
abbrev Pattern := Tree PLabel

/-- `T`-labelled nodes of a tree pattern must be leaves. -/
def Pattern.WellFormed (σ : Pattern) : Prop :=
  ∀ (p : List ℕ) (u : Pattern) (X : ℕ),
    σ.subtree? p = some u → u.label = PLabel.tvar X → u.children = []

/-- `IsMatch σ t ν`: the map `μ` sending the node at position `p` of the pattern `σ` to
the node at position `ν ++ p` of `t` is a match of `σ` in `t` with root `ν`:
every node of `σ` is mapped to a node of `t`, and
1. labels are mapped consistently;
2. node variables are mapped consistently (same node variable ⇒ same label);
3. tree variables are mapped consistently (same tree variable ⇒ isomorphic subtrees);
4. the number and order of children is preserved: a node of `σ` that is not labelled by a
   tree variable, with children `u₀ < … < u_{k-1}`, is mapped to a node with exactly the
   children `μ(u₀) < … < μ(u_{k-1})`.
(Condition 4 forces the `j`-th child of a pattern node to go to the `j`-th child of its
image, so a match with root `ν` is necessarily this map, which is injective.) -/
def IsMatch (σ : Pattern) (t : Tree ℕ) (ν : List ℕ) : Prop :=
  (∀ (p : List ℕ) (u : Pattern), σ.subtree? p = some u →
    ∃ w : Tree ℕ, t.subtree? (ν ++ p) = some w ∧
      match u.label with
      | PLabel.lab a => w.label = a ∧ w.children.length = u.children.length
      | PLabel.nvar _ => w.children.length = u.children.length
      | PLabel.tvar _ => True) ∧
  (∀ (p q : List ℕ) (u v : Pattern) (x : ℕ),
    σ.subtree? p = some u → σ.subtree? q = some v →
    u.label = PLabel.nvar x → v.label = PLabel.nvar x →
    (t.subtree? (ν ++ p)).map Tree.label = (t.subtree? (ν ++ q)).map Tree.label) ∧
  (∀ (p q : List ℕ) (u v : Pattern) (X : ℕ),
    σ.subtree? p = some u → σ.subtree? q = some v →
    u.label = PLabel.tvar X → v.label = PLabel.tvar X →
    t.subtree? (ν ++ p) = t.subtree? (ν ++ q))

/-- `context(t, ν)` and `context(t⋆, ν)` are isomorphic: `ν` is a node of both trees and
`t⋆` is obtained by plugging its own subtree at `ν` into `context(t, ν)`. -/
def SameContext (t tstar : Tree ℕ) (ν : List ℕ) : Prop :=
  (t.subtree? ν).isSome ∧
  ∃ u : Tree ℕ, tstar.subtree? ν = some u ∧ t.replace ν u = tstar

/-- A tree pattern transformation `ρ : σ ⇝ σ⋆` with body `σ` and head `σ⋆`. -/
structure Transformation where
  body : Pattern
  head : Pattern

/-- `ρ : σ ⇝ σ⋆` is a tree pattern transformation: `σ` and `σ⋆` are tree patterns, and
every (node or tree) variable occurring in `σ⋆` also occurs in `σ`. -/
def Transformation.WellFormed (ρ : Transformation) : Prop :=
  ρ.body.WellFormed ∧ ρ.head.WellFormed ∧
  ∀ (p : List ℕ) (u : Pattern), ρ.head.subtree? p = some u →
    (∀ a : ℕ, u.label ≠ PLabel.lab a) →
    ∃ (q : List ℕ) (v : Pattern), ρ.body.subtree? q = some v ∧ v.label = u.label

/-- `t ⇝_ρ t⋆`: there are a match of the body `σ` in `t` with root `ν` and a match of the
head `σ⋆` in `t⋆` with root `ν⋆` such that
1. `context(t, ν)` and `context(t⋆, ν⋆)` are isomorphic (in particular `ν = ν⋆`);
2. (i) nodes of `σ` and `σ⋆` labelled with the same node variable are mapped to nodes
   with the same label, and (ii) nodes of `σ` and `σ⋆` labelled with the same tree
   variable are mapped to roots of isomorphic subtrees of `t` and `t⋆`. -/
def Transforms (ρ : Transformation) (t tstar : Tree ℕ) : Prop :=
  ∃ ν : List ℕ,
    IsMatch ρ.body t ν ∧ IsMatch ρ.head tstar ν ∧ SameContext t tstar ν ∧
    (∀ (p q : List ℕ) (u v : Pattern) (x : ℕ),
      ρ.body.subtree? p = some u → ρ.head.subtree? q = some v →
      u.label = PLabel.nvar x → v.label = PLabel.nvar x →
      (t.subtree? (ν ++ p)).map Tree.label = (tstar.subtree? (ν ++ q)).map Tree.label) ∧
    (∀ (p q : List ℕ) (u v : Pattern) (X : ℕ),
      ρ.body.subtree? p = some u → ρ.head.subtree? q = some v →
      u.label = PLabel.tvar X → v.label = PLabel.tvar X →
      t.subtree? (ν ++ p) = tstar.subtree? (ν ++ q))

/-- `t ⇝^s_Γ t⋆`: `t` can be transformed into `t⋆` with transformations from `Γ` in at
most `s` steps (a sequence `t = t₀ ⇝_{ρ₁} t₁ ⇝ … ⇝_{ρ_k} t_k = t⋆` with `k ≤ s` and
every `ρᵢ ∈ Γ`; the intermediate trees are arbitrary `Σ`-labelled trees). -/
def ExplainsIn (Γ : List Transformation) : ℕ → Tree ℕ → Tree ℕ → Prop
  | 0, t, tstar => t = tstar
  | s + 1, t, tstar =>
    t = tstar ∨ ∃ t' : Tree ℕ, (∃ ρ ∈ Γ, Transforms ρ t t') ∧ ExplainsIn Γ s t' tstar

/-- An instance: the list of example pairs `(tᵢ, tᵢ⋆)` of `ℕ`-labelled ordered trees
(`s = 3` and `r = 2` are fixed and not part of the input). -/
structure Instance where
  pairs : List (Tree ℕ × Tree ℕ)

/-- Size of an instance: total number of nodes of all trees, each node additionally
counting the binary length of its label, plus one per pair. -/
def size (I : Instance) : ℕ :=
  (I.pairs.map (fun pr => 1 + pr.1.weight Nat.size + pr.2.weight Nat.size)).sum

/-- The fixed number of steps `s`. -/
def numSteps : ℕ := 3

/-- The fixed bound `r` on the number of transformations. -/
def numTransformations : ℕ := 2

/-- Yes-instances: there is a set `Γ` of at most `r = 2` tree pattern transformations
(given as a list; duplicates are harmless) that explains every pair in at most `s = 3`
steps. -/
def IsYes (I : Instance) : Prop :=
  ∃ Γ : List Transformation,
    Γ.length ≤ numTransformations ∧
    (∀ ρ ∈ Γ, ρ.WellFormed) ∧
    ∀ pr ∈ I.pairs, ExplainsIn Γ numSteps pr.1 pr.2

end Problem
