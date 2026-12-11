import Mathlib

/-!
# LearningTreeTransformations with `s = 3`, `r = 2`, on binary example trees

Decision version ("Is there such a set Γ?") of the problem LearningTreeTransformations
of Neider, Sabellek, Schmidt, Vehlken and Zeume, "Learning Tree Pattern Transformations",
in the restriction of Proposition 7: the number of steps is fixed to `s = 3`, the number of
transformations to `r = 2`, and all example trees are binary trees.
-/

namespace Problem

/-- Finite ordered labelled trees: a node carries a label and the ordered list of its
children. Two such trees are equal exactly when they are isomorphic as ordered labelled
trees in the sense of the paper (prefix-closed sets of positions in `ℕ*` with a labelling). -/
inductive OTree (α : Type) where
  | node : α → List (OTree α) → OTree α

namespace OTree

variable {α : Type}

/-- `IsSubtree s t`: `s` is the subtree `t_v` of `t` rooted at some node `v` of `t`. -/
inductive IsSubtree : OTree α → OTree α → Prop where
  | refl (t : OTree α) : IsSubtree t t
  | child {s c : OTree α} (a : α) (cs : List (OTree α)) :
      c ∈ cs → IsSubtree s c → IsSubtree s (node a cs)

/-- The label `a` occurs at some node of `t`. -/
def LabelOccurs (a : α) (t : OTree α) : Prop :=
  ∃ cs, IsSubtree (node a cs) t

/-- `t` is a binary tree: every node has at most two children. -/
def IsBinary (t : OTree α) : Prop :=
  ∀ a cs, IsSubtree (node a cs) t → cs.length ≤ 2

mutual
/-- Size of a tree: one per node plus the size `w a` of the label `a` of every node. -/
def size (w : α → ℕ) : OTree α → ℕ
  | node a cs => 1 + w a + sizeList w cs

/-- Sum of the sizes of a list of trees. -/
def sizeList (w : α → ℕ) : List (OTree α) → ℕ
  | [] => 0
  | c :: cs => size w c + sizeList w cs
end

/-- `AtSomeNode P t t'`: there is a node position `ν` (the same in `t` and `t'`) such that the
contexts `context(t, ν)` and `context(t', ν)` coincide and the subtrees `t_ν`, `t'_ν`
are related by `P`. -/
inductive AtSomeNode (P : OTree α → OTree α → Prop) : OTree α → OTree α → Prop where
  | here {t t' : OTree α} : P t t' → AtSomeNode P t t'
  | child {c c' : OTree α} (a : α) (l r : List (OTree α)) :
      AtSomeNode P c c' → AtSomeNode P (node a (l ++ c :: r)) (node a (l ++ c' :: r))

end OTree

/-- Labels of the (data) trees: the alphabet `Σ` is `ℕ`. -/
abbrev Tree : Type := OTree ℕ

/-- Labels of tree patterns: `Σ ⊎ N ⊎ T`, i.e. a label from `Σ = ℕ`, a node variable
(indexed by `ℕ`), or a tree variable (indexed by `ℕ`). -/
inductive PLabel where
  | lab : ℕ → PLabel
  | nvar : ℕ → PLabel
  | tvar : ℕ → PLabel

/-- A tree pattern is a `Σ ⊎ N ⊎ T`-labelled tree. -/
abbrev Pattern : Type := OTree PLabel

/-- A pattern is well formed when nodes labelled with tree variables are leaves. -/
def Pattern.WellFormed (σ : Pattern) : Prop :=
  ∀ X cs, OTree.IsSubtree (OTree.node (PLabel.tvar X) cs) σ → cs = []

/-- `MatchesAtRoot β θ σ t`: there is a match of the pattern `σ` into the tree `t` sending the
root of `σ` to the root of `t`, in which every node variable `x` is sent to nodes labelled
`β x` and every tree variable `X` is sent to nodes whose subtree is (isomorphic to) `θ X`.
Nodes labelled with a label or a node variable must be sent to nodes with exactly the
same number of children, in the same order (condition 4 of the paper); nodes labelled
with a tree variable are sent to an arbitrary node and capture its whole subtree.
Such a mapping is automatically injective. -/
inductive MatchesAtRoot (β : ℕ → ℕ) (θ : ℕ → Tree) : Pattern → Tree → Prop where
  | lab (a : ℕ) (ps : List Pattern) (ts : List Tree)
      (hlen : ps.length = ts.length)
      (hch : ∀ (i : ℕ) (hp : i < ps.length) (ht : i < ts.length),
        MatchesAtRoot β θ ps[i] ts[i]) :
      MatchesAtRoot β θ (.node (.lab a) ps) (.node a ts)
  | nvar (x b : ℕ) (ps : List Pattern) (ts : List Tree)
      (hb : β x = b)
      (hlen : ps.length = ts.length)
      (hch : ∀ (i : ℕ) (hp : i < ps.length) (ht : i < ts.length),
        MatchesAtRoot β θ ps[i] ts[i]) :
      MatchesAtRoot β θ (.node (.nvar x) ps) (.node b ts)
  | tvar (X : ℕ) (ps : List Pattern) (t : Tree)
      (ht : θ X = t) :
      MatchesAtRoot β θ (.node (.tvar X) ps) t

/-- A tree pattern transformation `ρ : σ ⇝ σ⋆` with body `σ` and head `σ⋆`. -/
structure Transformation where
  body : Pattern
  head : Pattern

/-- Validity of a transformation: body and head are tree patterns (tree variables only at
leaves), and every node or tree variable occurring in the head also occurs in the body. -/
def Transformation.Valid (ρ : Transformation) : Prop :=
  ρ.body.WellFormed ∧ ρ.head.WellFormed ∧
  (∀ x, OTree.LabelOccurs (PLabel.nvar x) ρ.head → OTree.LabelOccurs (PLabel.nvar x) ρ.body) ∧
  (∀ X, OTree.LabelOccurs (PLabel.tvar X) ρ.head → OTree.LabelOccurs (PLabel.tvar X) ρ.body)

/-- `Transforms ρ t t'` (`t ⇝ρ t'`): there is a node `ν` such that `t` and `t'` have the same
context at `ν`, the body of `ρ` matches `t_ν` with root `ν`, the head of `ρ` matches `t'_ν`
with root `ν`, and both matches agree on the values of node variables (labels) and tree
variables (subtrees). -/
def Transforms (ρ : Transformation) (t t' : Tree) : Prop :=
  OTree.AtSomeNode
    (fun u u' => ∃ (β : ℕ → ℕ) (θ : ℕ → Tree),
      MatchesAtRoot β θ ρ.body u ∧ MatchesAtRoot β θ ρ.head u')
    t t'

/-- `StepsAtMost Γ k t t'` (`t ⇝^k_Γ t'`): `t` can be transformed into `t'` by a sequence of
at most `k` applications of transformations from `Γ` (intermediate trees are arbitrary). -/
inductive StepsAtMost (Γ : List Transformation) : ℕ → Tree → Tree → Prop where
  | refl (k : ℕ) (t : Tree) : StepsAtMost Γ k t t
  | step {k : ℕ} {t t₁ t' : Tree} (ρ : Transformation) :
      ρ ∈ Γ → Transforms ρ t t₁ → StepsAtMost Γ k t₁ t' → StepsAtMost Γ (k + 1) t t'

/-- An instance: the list of example pairs `(t₁, t⋆₁), …, (tₙ, t⋆ₙ)` of `ℕ`-labelled ordered
trees. The parameters are fixed: `s = 3` and `r = 2`. -/
abbrev Instance : Type := List (Tree × Tree)

/-- Number of bits of the binary representation of a natural number (`1` for `0`). -/
def bitLength (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an instance: for each pair, one unit plus, for each node of both trees, one unit
plus the bit length of its label. -/
def size (I : Instance) : ℕ :=
  (I.map fun p => 1 + p.1.size bitLength + p.2.size bitLength).sum

/-- Number of steps, fixed to `s = 3`. -/
def s : ℕ := 3

/-- Number of transformations, fixed to `r = 2`. -/
def r : ℕ := 2

/-- Yes-instances: all example trees are binary trees, and there is a set `Γ` of at most
`r = 2` tree pattern transformations such that `tᵢ ⇝^s_Γ t⋆ᵢ` with `s = 3` for all `i`. -/
def IsYes (I : Instance) : Prop :=
  (∀ p ∈ I, p.1.IsBinary ∧ p.2.IsBinary) ∧
  ∃ Γ : List Transformation, Γ.length ≤ r ∧ (∀ ρ ∈ Γ, ρ.Valid) ∧
    ∀ p ∈ I, StepsAtMost Γ s p.1 p.2

end Problem
