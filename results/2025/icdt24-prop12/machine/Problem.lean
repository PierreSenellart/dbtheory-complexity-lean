import Mathlib

/-!
# Testing tree pattern transformations with interval variables

Formalisation of the decision problem of Proposition 12 of
"Learning Tree Pattern Transformations" (Neider, Sabellek, Schmidt, Vehlken, Zeume):

  Input: a tree pattern transformation `ρ : σ ⇝ σ⋆` with interval variables and
         two trees `t`, `t⋆`.
  Question: does `ρ` transform `t` into `t⋆`, i.e. `t ⇝ρ t⋆`?

Labels (the alphabet `Σ`) and the names of node, tree and interval variables are
natural numbers.
-/

namespace Problem

/-- Finite ordered labelled trees: a node carries a label and the ordered list of
its children. -/
inductive OTree (α : Type) where
  | node : α → List (OTree α) → OTree α

namespace OTree

variable {α : Type}

/-- Label of the root. -/
def label : OTree α → α
  | node a _ => a

/-- Ordered list of children of the root. -/
def children : OTree α → List (OTree α)
  | node _ cs => cs

/-- The subtree `t_v` rooted at position `v` (a Dewey address: the list of child
indices, counted from `0`, on the path from the root), if `v` is a node of `t`. -/
def subtreeAt : OTree α → List ℕ → Option (OTree α)
  | t, [] => some t
  | node _ cs, i :: p =>
      match cs[i]? with
      | some c => subtreeAt c p
      | none => none

/-- Plugging a tree `s` into the context `context(t, v)`: the subtree of `t` at
position `v` is replaced by `s` (and `t` is left unchanged if `v` is not a node of `t`). -/
def replaceAt : OTree α → List ℕ → OTree α → OTree α
  | _, [], s => s
  | node a cs, i :: p, s =>
      node a (cs.mapIdx fun j c => if j = i then replaceAt c p s else c)

/-- All node labels of a tree, in preorder. -/
def labels : OTree α → List α
  | node a cs => a :: (cs.attach.flatMap fun ⟨c, _⟩ => labels c)

/-- All subtrees `t_v` of a tree (one for each node `v`), in preorder. -/
def subtrees : OTree α → List (OTree α)
  | node a cs => node a cs :: (cs.attach.flatMap fun ⟨c, _⟩ => subtrees c)

/-- Every node whose label satisfies `P` is a leaf. -/
def LeavesOnly (P : α → Prop) (t : OTree α) : Prop :=
  ∀ s ∈ t.subtrees, P s.label → s.children = []

/-- Number of nodes plus the sum of the binary lengths of the encodings of the labels. -/
def encSize (w : α → ℕ) : OTree α → ℕ
  | node a cs => 1 + w a + (cs.attach.map fun ⟨c, _⟩ => encSize w c).sum

end OTree

/-- The labels of tree patterns with interval variables: the disjoint union
`Σ ⊎ N ⊎ T ⊎ I` of labels, node variables, tree variables and interval variables. -/
inductive PLabel where
  | sym : ℕ → PLabel
  | nodeVar : ℕ → PLabel
  | treeVar : ℕ → PLabel
  | intVar : ℕ → PLabel
  deriving DecidableEq, Repr

namespace PLabel

/-- The label is a variable (an element of `N ⊎ T ⊎ I`). -/
def IsVar : PLabel → Prop
  | sym _ => False
  | _ => True

/-- The label is a tree variable or an interval variable (an element of `T ⊎ I`). -/
def IsTreeOrIntVar : PLabel → Prop
  | treeVar _ => True
  | intVar _ => True
  | _ => False

/-- Binary length of the number carried by a pattern label. -/
def encSize : PLabel → ℕ
  | sym n => Nat.size n
  | nodeVar n => Nat.size n
  | treeVar n => Nat.size n
  | intVar n => Nat.size n

end PLabel

/-- A tree pattern with interval variables: a `Σ ⊎ N ⊎ T ⊎ I`-labelled tree.
(That `T`- and `I`-labelled nodes are leaves is required by `Pattern.WellFormed`.) -/
abbrev Pattern := OTree PLabel

/-- `T`- and `I`-labelled nodes of the pattern are leaves. -/
def Pattern.WellFormed (σ : Pattern) : Prop :=
  OTree.LeavesOnly PLabel.IsTreeOrIntVar σ

/-- A valuation of the variables: a node variable is sent to the label of the tree
nodes it is mapped to, a tree variable to the (isomorphism class of the) subtree it is
mapped to, an interval variable to the sequence of subtrees rooted at the interval it
is mapped to. -/
structure Valuation where
  nodeVal : ℕ → ℕ
  treeVal : ℕ → OTree ℕ
  intVal : ℕ → List (OTree ℕ)

mutual
/-- `Matches θ σ s`: there is a match of the pattern `σ` into the tree `s` whose root
is mapped to `{root of s}` and whose image of every variable is consistent with `θ`.
The root of `σ` is here a `Σ`-, `N`- or `T`-labelled node. Children are matched by
`MatchesSeq`, which expresses that a node with children `u₁ < … < u_k` is mapped to a
node whose children are exactly `µ(u₁) < … < µ(u_k)` (concatenated in this order). -/
inductive Matches (θ : Valuation) : Pattern → OTree ℕ → Prop
  | sym (a : ℕ) (cs : List Pattern) (ds : List (OTree ℕ)) :
      MatchesSeq θ cs ds → Matches θ (.node (.sym a) cs) (.node a ds)
  | nodeVar (x : ℕ) (cs : List Pattern) (ds : List (OTree ℕ)) :
      MatchesSeq θ cs ds → Matches θ (.node (.nodeVar x) cs) (.node (θ.nodeVal x) ds)
  | treeVar (X : ℕ) :
      Matches θ (.node (.treeVar X) []) (θ.treeVal X)

/-- `MatchesSeq θ cs ds`: the sequence of sibling pattern nodes `cs` is mapped onto the
whole sequence of sibling trees `ds`, in order: an interval-variable leaf `Z` captures a
(possibly empty) contiguous block of siblings, whose sequence of subtrees is `θ.intVal Z`;
any other pattern node captures exactly one sibling. -/
inductive MatchesSeq (θ : Valuation) : List Pattern → List (OTree ℕ) → Prop
  | nil : MatchesSeq θ [] []
  | interval (Z : ℕ) (cs : List Pattern) (ds : List (OTree ℕ)) :
      MatchesSeq θ cs ds →
      MatchesSeq θ (.node (.intVar Z) [] :: cs) (θ.intVal Z ++ ds)
  | single (c : Pattern) (cs : List Pattern) (d : OTree ℕ) (ds : List (OTree ℕ)) :
      Matches θ c d → MatchesSeq θ cs ds → MatchesSeq θ (c :: cs) (d :: ds)
end

/-- `MatchesWithRoot θ σ t v`: there is a match of `σ` into `t` with root `v`
(the root of `σ` is mapped to `{v}`), consistent with `θ`. If the root of `σ` is an
interval-variable leaf `Z`, it is mapped to the one-node interval `{v}`, which requires
`v` to be a child of some node (i.e. `v` is not the root of `t`). -/
def MatchesWithRoot (θ : Valuation) (σ : Pattern) (t : OTree ℕ) (v : List ℕ) : Prop :=
  ∃ s, t.subtreeAt v = some s ∧
    match σ with
    | .node (.intVar Z) cs => cs = [] ∧ v ≠ [] ∧ θ.intVal Z = [s]
    | _ => Matches θ σ s

/-- A tree pattern transformation `ρ : σ ⇝ σ⋆` with interval variables transforms
`t` into `t⋆` (`t ⇝ρ t⋆`): there are a match of `σ` into `t` with root `v` and a match
of `σ⋆` into `t⋆` with root `v⋆` such that `context(t, v)` and `context(t⋆, v⋆)` are
isomorphic (so `v⋆ = v` and `t⋆` is `t` with `t_v` replaced by `t⋆_v`), and every
variable occurring in both `σ` and `σ⋆` is mapped consistently (same label for node
variables, isomorphic subtrees for tree variables, same length and isomorphic subtree
sequences for interval variables), as expressed by a common valuation `θ`. -/
def Transforms (σ σ' : Pattern) (t t' : OTree ℕ) : Prop :=
  ∃ (θ : Valuation) (v : List ℕ),
    MatchesWithRoot θ σ t v ∧ MatchesWithRoot θ σ' t' v ∧
    ∃ s', t'.subtreeAt v = some s' ∧ t' = t.replaceAt v s'

/-- An instance: a candidate tree pattern transformation `body ⇝ head` with interval
variables, a source tree `t` and a target tree `t⋆`. -/
structure Instance where
  body : Pattern
  head : Pattern
  source : OTree ℕ
  target : OTree ℕ

/-- Size: total number of nodes of the four trees, plus the binary length of every
label and variable name. -/
def size (I : Instance) : ℕ :=
  I.body.encSize PLabel.encSize + I.head.encSize PLabel.encSize +
    I.source.encSize Nat.size + I.target.encSize Nat.size

/-- Yes-instances: `body ⇝ head` is a tree pattern transformation with interval
variables (tree- and interval-variable nodes are leaves in both patterns, and every
variable occurring in the head also occurs in the body), and it transforms the source
tree into the target tree. -/
def IsYes (I : Instance) : Prop :=
  I.body.WellFormed ∧ I.head.WellFormed ∧
  (∀ l ∈ I.head.labels, l.IsVar → l ∈ I.body.labels) ∧
  Transforms I.body I.head I.source I.target

end Problem
