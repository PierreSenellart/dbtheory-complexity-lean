import Mathlib

/-!
# WhyMinimal_PT[Q] for Datalog queries Q (Calautti, Livshits, Pieris, Schneider, PODS 2024)

The family of decision problems `WhyMinimal_PT[Q]` of Section 3.2 of the paper, for
`PT ∈ {ALL, NR, UN}` and `Q` an arbitrary Datalog query (the class `Dat`).
The fixed part is the class `PT` together with the query `Q = (Σ, R)`; the measured part is a
database `D`, a tuple `t̄` and a database `D'`.
-/

namespace Problem

/-! ## Relational vocabulary (Section 2) -/

/-- A relation name with its associated arity, `R/n`. Relation names are natural numbers;
two predicates are equal iff they have the same name and the same arity. -/
structure Pred where
  name : ℕ
  arity : ℕ
  deriving DecidableEq

/-- A fact `R(c₁, …, cₙ)`: a predicate applied to a tuple of constants. Constants (the set `C`)
are natural numbers. -/
structure Fact where
  pred : Pred
  args : List ℕ
  deriving DecidableEq

/-- A constant-free relational atom `R(x₁, …, xₙ)` as used in Datalog rules: a predicate
applied to a tuple of variables. Variables (the set `V`) are natural numbers. -/
structure Atom where
  pred : Pred
  args : List ℕ
  deriving DecidableEq

/-- An atom is over its predicate's arity: the tuple has length `ar(R)`. -/
def Atom.WellFormed (a : Atom) : Prop := a.args.length = a.pred.arity

/-- A fact is well formed when its tuple has length `ar(R)`. -/
def Fact.WellFormed (f : Fact) : Prop := f.args.length = f.pred.arity

/-- The fact `R(h(x̄))` obtained by applying a map `h : V → C` to an atom `R(x̄)`. -/
def Atom.inst (h : ℕ → ℕ) (a : Atom) : Fact := ⟨a.pred, a.args.map h⟩

/-- The active domain `dom(D)`: the constants occurring in the database `D`. -/
def dom (D : Finset Fact) : Set ℕ := {c | ∃ f ∈ D, c ∈ f.args}

/-! ## Datalog programs and queries (Section 2.1) -/

/-- A Datalog rule `R₀(x̄₀) :– R₁(x̄₁), …, Rₙ(x̄ₙ)`. -/
structure Rule where
  head : Atom
  body : List Atom
  deriving DecidableEq

/-- Syntactic conditions on a rule: `n ≥ 1`, all atoms respect arities, and every variable
of the head occurs in the body. -/
def Rule.WellFormed (r : Rule) : Prop :=
  r.body ≠ [] ∧ r.head.WellFormed ∧ (∀ a ∈ r.body, a.WellFormed) ∧
    ∀ x ∈ r.head.args, ∃ a ∈ r.body, x ∈ a.args

/-- A Datalog program: a finite set of rules. -/
abbrev Program := Finset Rule

/-- The predicates occurring in `Σ`. -/
def preds (Sig : Program) : Set Pred :=
  {p | ∃ r ∈ Sig, r.head.pred = p ∨ ∃ a ∈ r.body, a.pred = p}

/-- The intensional schema `idb(Σ)`: predicates occurring in the head of some rule. -/
def idb (Sig : Program) : Set Pred := {p | ∃ r ∈ Sig, r.head.pred = p}

/-- The extensional schema `edb(Σ)`: predicates occurring in `Σ` that are not intensional. -/
def edb (Sig : Program) : Set Pred := preds Sig \ idb Sig

/-- The schema `sch(Σ) = edb(Σ) ∪ idb(Σ)`. -/
def sch (Sig : Program) : Set Pred := edb Sig ∪ idb Sig

/-- `D` is a database over `edb(Σ)`: every fact uses an extensional predicate of `Σ`
with a tuple of the right arity. -/
def DatabaseOver (Sig : Program) (D : Finset Fact) : Prop :=
  ∀ f ∈ D, f.pred ∈ edb Sig ∧ f.WellFormed

/-- `base(D, Σ)`: facts over `sch(Σ)` whose constants are in `dom(D)`. -/
def base (D : Finset Fact) (Sig : Program) : Set Fact :=
  {f | f.pred ∈ sch Sig ∧ f.WellFormed ∧ ∀ c ∈ f.args, c ∈ dom D}

/-! ## Proof trees (Definitions 2.1, 2.3, 2.5) -/

/-- A finite labeled rooted tree whose nodes are labeled by facts. The children of a node are
stored in a list; the order of this list carries no meaning (see `Iso` and `IsProofTree`). -/
inductive PTree where
  | node (label : Fact) (children : List PTree)

namespace PTree

/-- The label `λ(v)` of the root `v` of a tree. -/
def label : PTree → Fact
  | node l _ => l

/-- The list of the immediate subtrees of the root. -/
def children : PTree → List PTree
  | node _ cs => cs

end PTree

/-- `IsSubtree s T`: `s = T[v]` for some node `v` of `T`. -/
inductive IsSubtree : PTree → PTree → Prop
  | refl (T : PTree) : IsSubtree T T
  | child {s c T : PTree} : c ∈ T.children → IsSubtree s c → IsSubtree s T

/-- `IsProperSubtree s T`: `s = T[u]` for some node `u` reachable by a nonempty path from the
root of `T`. -/
def IsProperSubtree (s T : PTree) : Prop := ∃ c ∈ T.children, IsSubtree s c

/-- Isomorphism `T ≈ T'` of rooted labeled trees: a label-preserving bijection between nodes
that preserves edges in both directions. Equivalently: equal root labels and a bijection
between the children of the roots matching each child with an isomorphic one. -/
inductive Iso : PTree → PTree → Prop
  | mk (a : Fact) (cs ds : List PTree) (σ : Fin cs.length ≃ Fin ds.length)
      (h : ∀ i, Iso (cs.get i) (ds.get (σ i))) : Iso (.node a cs) (.node a ds)

/-- Definition 2.1: `T` is a proof tree of `α` w.r.t. `D` and `Σ`. Every node is labeled
by an element of `base(D, Σ)`, the root is labeled by `α`, every leaf is labeled by a fact
of `D`, and every node with children `u₁, …, uₙ` is obtained by some rule
`R₀(x̄₀) :– R₁(x̄₁), …, Rₙ(x̄ₙ) ∈ Σ` and some `h` with `λ(v) = R₀(h(x̄₀))` and, for some
enumeration of the children, `λ(uᵢ) = Rᵢ(h(x̄ᵢ))`. -/
def IsProofTree (Sig : Program) (D : Finset Fact) (α : Fact) (T : PTree) : Prop :=
  T.label = α ∧
    ∀ s, IsSubtree s T →
      s.label ∈ base D Sig ∧
      (s.children = [] → s.label ∈ D) ∧
      (s.children ≠ [] → ∃ r ∈ Sig, ∃ h : ℕ → ℕ,
          s.label = r.head.inst h ∧
          (s.children.map PTree.label).Perm (r.body.map (Atom.inst h)))

/-- Definition 2.3: `T` is non-recursive: no node has a proper descendant with the same label. -/
def IsNonRecursive (T : PTree) : Prop :=
  ∀ s, IsSubtree s T → ∀ s', IsProperSubtree s' s → s.label ≠ s'.label

/-- Definition 2.5: `T` is unambiguous: two nodes with the same label root isomorphic
subtrees. -/
def IsUnambiguous (T : PTree) : Prop :=
  ∀ s, IsSubtree s T → ∀ s', IsSubtree s' T → s.label = s'.label → Iso s s'

/-- The three classes of proof trees ALL, NR and UN considered by the result
(one value per case). -/
inductive Case where
  | ALL
  | NR
  | UN
  deriving DecidableEq

/-- Membership of a tree in the class `PT`. -/
def InClass : Case → PTree → Prop
  | .ALL, _ => True
  | .NR, T => IsNonRecursive T
  | .UN, T => IsUnambiguous T

/-- `support(T)`: the set of labels of the leaves of `T`. -/
def support (T : PTree) : Set Fact :=
  {f | ∃ s, IsSubtree s T ∧ s.children = [] ∧ s.label = f}

/-! ## WhyMinimal-provenance (Section 3.2) -/

/-- `T` is a `PT`-minimal proof tree of `α` w.r.t. `D` and `Σ`: there is no proof tree
`T' ∈ PT` of `α` w.r.t. `D` and `Σ` with `support(T') ⊊ support(T)`. -/
def IsPTMinimal (pt : Case) (Sig : Program) (D : Finset Fact) (α : Fact) (T : PTree) :
    Prop :=
  IsProofTree Sig D α T ∧
    ¬ ∃ T', InClass pt T' ∧ IsProofTree Sig D α T' ∧ support T' ⊂ support T

/-- Definition 3.3: `D' ∈ whymin_PT(t̄, D, Q)` for `Q = (Σ, R)`: `D'` is the support of some
`PT`-minimal proof tree of `R(t̄)` w.r.t. `D` and `Σ` belonging to `PT`. -/
def InWhyMin (pt : Case) (Sig : Program) (R : Pred) (D : Finset Fact) (t : List ℕ)
    (D' : Finset Fact) : Prop :=
  ∃ T, InClass pt T ∧ IsPTMinimal pt Sig D ⟨R, t⟩ T ∧ support T = ↑D'

/-! ## The decision problems `WhyMinimal_PT[Q]`, `Q ∈ Dat` -/

/-- The fixed part: a class `PT` of proof trees and a Datalog query `Q = (Σ, R)` with
`Σ` a Datalog program (all rules well formed) and `R ∈ idb(Σ)`. -/
structure Param where
  pt : Case
  program : Program
  answer : Pred
  program_wf : ∀ r ∈ program, r.WellFormed
  answer_idb : answer ∈ idb program

/-- The case (class of proof trees) of a fixed part. -/
def caseOf (p : Param) : Case := p.pt

/-- The measured part: a database `D`, a tuple `t̄`, and a database `D'`. -/
structure Instance where
  db : Finset Fact
  tuple : List ℕ
  sub : Finset Fact
  deriving DecidableEq

/-- Length of the binary representation of a natural number (at least one bit). -/
def bitLength (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Size of a fact: one symbol for the fact, plus the binary encodings of the relation name,
of the arity, and of each constant of its tuple. -/
def factSize (f : Fact) : ℕ :=
  1 + bitLength f.pred.name + bitLength f.pred.arity + (f.args.map bitLength).sum

/-- Size of an instance: total size of the facts of `D` and of `D'` plus the binary sizes of
the constants of `t̄` (one extra symbol per tuple position). -/
def size (x : Instance) : ℕ :=
  x.db.sum factSize + x.sub.sum factSize + (x.tuple.map (fun c => 1 + bitLength c)).sum + 1

/-- Yes-instances of `WhyMinimal_PT[Q]`: `D` is a database over `edb(Σ)`,
`t̄ ∈ dom(D)^{ar(R)}`, `D' ⊆ D`, and `D' ∈ whymin_PT(t̄, D, Q)`. -/
def IsYes (p : Param) (x : Instance) : Prop :=
  DatabaseOver p.program x.db ∧
    x.tuple.length = p.answer.arity ∧ (∀ c ∈ x.tuple, c ∈ dom x.db) ∧
    x.sub ⊆ x.db ∧
    InWhyMin p.pt p.program p.answer x.db x.tuple x.sub

end Problem
