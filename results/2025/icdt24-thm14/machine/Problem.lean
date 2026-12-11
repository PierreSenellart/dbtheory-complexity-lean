import Mathlib

/-!
# Testing tree pattern transformations with interval variables

Decision problem of Theorem 14 of "Learning Tree Pattern Transformations"
(Neider, Sabellek, Schmidt, Vehlken, Zeume): given a tree pattern
transformation `ρ : σ ⇝ σ⋆` with interval variables in which each interval
variable occurs at most once in `σ` and at most once in `σ⋆`, and two trees
`t`, `t⋆`, does `ρ` transform `t` into `t⋆`?
-/

namespace Problem

/-- Finite, labelled, ordered trees: a node carries a label and the ordered
list of its children. Two trees are equal exactly when they are isomorphic
as labelled ordered trees. -/
inductive OTree (α : Type) : Type where
  | node : α → List (OTree α) → OTree α

namespace OTree

variable {α : Type}

/-- Label of the root. -/
def label : OTree α → α
  | node a _ => a

/-- Children of the root, in order. -/
def children : OTree α → List (OTree α)
  | node _ cs => cs

mutual
  /-- All node labels of a tree, in preorder (with repetitions). -/
  def labels : OTree α → List α
    | node a cs => a :: labelsList cs

  /-- All node labels of a list of trees, in preorder (with repetitions). -/
  def labelsList : List (OTree α) → List α
    | [] => []
    | c :: cs => labels c ++ labelsList cs
end

mutual
  /-- Weighted number of nodes: the sum of `w a` over all node labels `a`. -/
  def weight (w : α → ℕ) : OTree α → ℕ
    | node a cs => w a + weightList w cs

  /-- Weighted number of nodes of a list of trees. -/
  def weightList (w : α → ℕ) : List (OTree α) → ℕ
    | [] => 0
    | c :: cs => weight w c + weightList w cs
end

mutual
  /-- Every node whose label satisfies `P` is a leaf. -/
  def LeavesOnly (P : α → Prop) : OTree α → Prop
    | node a cs => (P a → cs = []) ∧ LeavesOnlyList P cs

  /-- `LeavesOnly` for every tree of a list. -/
  def LeavesOnlyList (P : α → Prop) : List (OTree α) → Prop
    | [] => True
    | c :: cs => LeavesOnly P c ∧ LeavesOnlyList P cs
end

end OTree

/-- Labels of tree patterns with interval variables: the disjoint union
`Σ ⊎ N ⊎ T ⊎ I` of labels, node variables, tree variables and interval
variables. Each of the four sets is represented by `ℕ`. -/
inductive PLabel : Type where
  /-- a label from `Σ` -/
  | lab : ℕ → PLabel
  /-- a node variable from `N` -/
  | nvar : ℕ → PLabel
  /-- a tree variable from `T` -/
  | tvar : ℕ → PLabel
  /-- an interval variable from `I` -/
  | ivar : ℕ → PLabel
  deriving DecidableEq

/-- Bit length of the index carried by a pattern label. -/
def PLabel.bits : PLabel → ℕ
  | lab a => Nat.size a
  | nvar x => Nat.size x
  | tvar X => Nat.size X
  | ivar Z => Nat.size Z

/-- Tree patterns with interval variables: `Σ ⊎ N ⊎ T ⊎ I`-labelled trees.
(That `T`- and `I`-labelled nodes are leaves is a well-formedness condition,
see `Pattern.WellFormed`.) -/
abbrev Pattern : Type := OTree PLabel

/-- A tree pattern with interval variables is well formed if its `T`- and
`I`-labelled nodes are leaves. -/
def Pattern.WellFormed (p : Pattern) : Prop :=
  p.LeavesOnly (fun l => (∃ X, l = .tvar X) ∨ (∃ Z, l = .ivar Z))

/-- Number of occurrences of the interval variable `Z` in a pattern. -/
def Pattern.ivarCount (p : Pattern) (Z : ℕ) : ℕ :=
  (p.labels.filter (fun l => decide (l = .ivar Z))).length

/-- A label is a variable (node, tree, or interval variable). -/
def PLabel.IsVar : PLabel → Prop
  | lab _ => False
  | _ => True

/-- The common assignment of the variables of body and head: a label for
each node variable, a tree for each tree variable, and a (possibly empty)
sequence of trees for each interval variable. -/
structure Valuation : Type where
  nodeVal : ℕ → ℕ
  treeVal : ℕ → OTree ℕ
  intervalVal : ℕ → List (OTree ℕ)

mutual
  /-- `MatchTree θ p s`: the pattern `p` (whose root is not an interval
  variable) matches the tree `s` with the root of `p` mapped to the root of
  `s`, consistently with `θ`:
  * a `Σ`-labelled pattern node is mapped to a node with the same label;
  * a node-variable `x` node is mapped to a node labelled `θ.nodeVal x`;
  * for `Σ`- and `N`-labelled pattern nodes, the children of the image are
    exactly the concatenation, in order, of the images of the children;
  * a tree-variable `X` leaf captures the whole subtree `θ.treeVal X`. -/
  inductive MatchTree (θ : Valuation) : Pattern → OTree ℕ → Prop
    | lab (a : ℕ) (ps : List Pattern) (cs : List (OTree ℕ)) :
        MatchForest θ ps cs → MatchTree θ (.node (.lab a) ps) (.node a cs)
    | nvar (x : ℕ) (ps : List Pattern) (cs : List (OTree ℕ)) :
        MatchForest θ ps cs → MatchTree θ (.node (.nvar x) ps) (.node (θ.nodeVal x) cs)
    | tvar (X : ℕ) (ps : List Pattern) :
        MatchTree θ (.node (.tvar X) ps) (θ.treeVal X)

  /-- `MatchForest θ ps cs`: the ordered list of sibling patterns `ps` matches
  the ordered list of sibling trees `cs`: an interval-variable `Z` node
  captures a contiguous (possibly empty) block of consecutive siblings, which
  must be `θ.intervalVal Z`; every other pattern node captures exactly one
  sibling via `MatchTree`. -/
  inductive MatchForest (θ : Valuation) : List Pattern → List (OTree ℕ) → Prop
    | nil : MatchForest θ [] []
    | ivar (Z : ℕ) (ps : List Pattern) (rest : List Pattern) (cs : List (OTree ℕ)) :
        MatchForest θ rest cs →
        MatchForest θ (.node (.ivar Z) ps :: rest) (θ.intervalVal Z ++ cs)
    | cons (p : Pattern) (rest : List Pattern) (c : OTree ℕ) (cs : List (OTree ℕ)) :
        MatchTree θ p c → MatchForest θ rest cs → MatchForest θ (p :: rest) (c :: cs)
end

/-- `RootMatch θ p s`: the pattern `p` matches, consistently with `θ`, with
its root mapped to the singleton consisting of the root of `s`, where `s` is
the subtree rooted at a node that has a parent. If the root of `p` is an
interval variable `Z`, its image is the one-node interval `{root of s}`, so
`θ.intervalVal Z = [s]`. -/
def RootMatch (θ : Valuation) (p : Pattern) (s : OTree ℕ) : Prop :=
  MatchTree θ p s ∨ ∃ Z ps, p = .node (.ivar Z) ps ∧ θ.intervalVal Z = [s]

/-- `InContext R t t'`: `t'` is obtained from `t` by replacing the subtree
rooted at some non-root node `ν` of `t`, say `s`, by a tree `s'` with
`R s s'`; equivalently, the contexts `context(t, ν)` and `context(t', ν')`
are isomorphic (with `ν'` at the same position as `ν`), the subtree of `t`
at `ν` is `s`, and the subtree of `t'` at `ν'` is `s'`. -/
inductive InContext (R : OTree ℕ → OTree ℕ → Prop) : OTree ℕ → OTree ℕ → Prop
  | here (a : ℕ) (l r : List (OTree ℕ)) (s s' : OTree ℕ) :
      R s s' → InContext R (.node a (l ++ s :: r)) (.node a (l ++ s' :: r))
  | inside (a : ℕ) (l r : List (OTree ℕ)) (c c' : OTree ℕ) :
      InContext R c c' → InContext R (.node a (l ++ c :: r)) (.node a (l ++ c' :: r))

/-- `t ⇝ρ t⋆` for `ρ : σ ⇝ σ⋆`: there are a match of `σ` into `t` with root
`ν` and a match of `σ⋆` into `t⋆` with root `ν⋆` such that the contexts
`context(t, ν)` and `context(t⋆, ν⋆)` are isomorphic and all variables are
mapped consistently, within each pattern and between body and head (the
common valuation `θ`). Either `ν` is the root of `t` (and `ν⋆` the root of
`t⋆`), or `ν` is a non-root node. -/
def Transforms (σ σs : Pattern) (t ts : OTree ℕ) : Prop :=
  ∃ θ : Valuation,
    (MatchTree θ σ t ∧ MatchTree θ σs ts) ∨
    InContext (fun s s' => RootMatch θ σ s ∧ RootMatch θ σs s') t ts

/-- An instance: a tree pattern transformation `ρ : body ⇝ head` with interval
variables, and a pair of `Σ`-labelled trees `(source, target)` = `(t, t⋆)`.
Labels of `Σ` and variables are natural numbers. -/
structure Instance : Type where
  body : Pattern
  head : Pattern
  source : OTree ℕ
  target : OTree ℕ

/-- Size of an instance: total number of nodes of the four trees, where each
node additionally counts the bit length of its label (or variable index). -/
def size (I : Instance) : ℕ :=
  I.body.weight (fun l => 1 + l.bits) + I.head.weight (fun l => 1 + l.bits) +
    I.source.weight (fun a => 1 + Nat.size a) + I.target.weight (fun a => 1 + Nat.size a)

/-- Yes-instances: `body` and `head` are well-formed tree patterns with
interval variables, every variable of `head` occurs in `body` (so that
`body ⇝ head` is a tree pattern transformation), each interval variable
occurs at most once in `body` and at most once in `head`, and the
transformation transforms `source` into `target`. -/
def IsYes (I : Instance) : Prop :=
  I.body.WellFormed ∧ I.head.WellFormed ∧
  (∀ l ∈ I.head.labels, l.IsVar → l ∈ I.body.labels) ∧
  (∀ Z : ℕ, I.body.ivarCount Z ≤ 1 ∧ I.head.ivarCount Z ≤ 1) ∧
  Transforms I.body I.head I.source I.target

end Problem
