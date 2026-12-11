import Mathlib

/-!
# WhyMultiplicity_UN[C] for C ∈ {Dat, LDat}, in data complexity

Formalization of the family of decision problems `WhyMultiplicity_UN[Q]` of
Calautti, Livshits, Pieris, Schneider, "Below and Above Why-Provenance for Datalog
Queries" (PODS 2024), Section 3.3, where `Q` ranges over the Datalog queries of a
class `C ∈ {Dat, LDat}`.

Constants, variables and predicate (relation) names are all encoded by natural numbers;
the sets of constants and of variables are kept apart by the types in which they occur
(atoms of rules mention only variables, facts mention only constants).
-/

namespace Problem

/-! ## Syntax -/

/-- A constant-free relational atom `R(x̄)`: a predicate name and a tuple of variables. -/
structure Atom where
  pred : ℕ
  args : List ℕ
  deriving DecidableEq

/-- A fact `R(c̄)`: a predicate name and a tuple of constants. -/
structure Fact where
  pred : ℕ
  args : List ℕ
  deriving DecidableEq

/-- A Datalog rule `R₀(x̄₀) :– R₁(x̄₁), …, Rₙ(x̄ₙ)`; the body is the sequence of its atoms. -/
structure Rule where
  head : Atom
  body : List Atom
  deriving DecidableEq

/-- A Datalog program: a finite set of rules (given as a list). -/
structure Program where
  rules : List Rule

/-- A Datalog query `Q = (Σ, R)`. -/
structure Query where
  program : Program
  answerPred : ℕ

namespace Program

/-- All atoms occurring in the program (heads and bodies). -/
def atoms (prog : Program) : List Atom :=
  prog.rules.flatMap fun r => r.head :: r.body

/-- `sch(Σ)`: the predicates occurring in `Σ`. -/
def sch (prog : Program) : Set ℕ := {P | ∃ a ∈ prog.atoms, a.pred = P}

/-- `idb(Σ)`: the intensional predicates, i.e. those occurring in the head of a rule. -/
def idb (prog : Program) : Set ℕ := {P | ∃ r ∈ prog.rules, r.head.pred = P}

/-- `edb(Σ)`: the extensional predicates, i.e. those of `sch(Σ)` that are not intensional. -/
def edb (prog : Program) : Set ℕ := {P | P ∈ prog.sch ∧ P ∉ prog.idb}

/-- `ar(P)`: the arity of predicate `P` in `Σ` (length of the argument tuple of the first atom
of `Σ` with predicate `P`; under `Program.ArityConsistent` all such atoms agree). -/
def arity (prog : Program) (P : ℕ) : ℕ :=
  ((prog.atoms.find? fun a => a.pred == P).map fun a => a.args.length).getD 0

/-- Σ is a program over a schema: every predicate is used with a single arity. -/
def ArityConsistent (prog : Program) : Prop :=
  ∀ a ∈ prog.atoms, ∀ b ∈ prog.atoms, a.pred = b.pred → a.args.length = b.args.length

/-- A rule is well formed: its body has `n ≥ 1` atoms and every variable of the head occurs
in the body. -/
def RuleWF (r : Rule) : Prop :=
  r.body ≠ [] ∧ ∀ x ∈ r.head.args, ∃ b ∈ r.body, x ∈ b.args

/-- A Datalog program: arity-consistent and consisting of well-formed rules. -/
def WellFormed (prog : Program) : Prop :=
  prog.ArityConsistent ∧ ∀ r ∈ prog.rules, RuleWF r

/-- Linear Datalog program: each rule body contains at most one atom over `idb(Σ)`
(atoms of the body counted as positions of the body sequence). -/
def IsLinear (prog : Program) : Prop :=
  ∀ r ∈ prog.rules, (r.body.filter fun a => decide (∃ r' ∈ prog.rules, r'.head.pred = a.pred)).length ≤ 1

/-- A fact over `sch(Σ)`, with the right arity. -/
def FactOverSch (prog : Program) (f : Fact) : Prop :=
  f.pred ∈ prog.sch ∧ f.args.length = prog.arity f.pred

/-- A fact over `edb(Σ)`, with the right arity. -/
def FactOverEdb (prog : Program) (f : Fact) : Prop :=
  f.pred ∈ prog.edb ∧ f.args.length = prog.arity f.pred

end Program

/-- The image `R(h(x̄))` of an atom under a map `h` from variables to constants. -/
def Atom.ground (h : ℕ → ℕ) (a : Atom) : Fact :=
  ⟨a.pred, a.args.map h⟩

/-- The two classes of Datalog queries considered: all Datalog queries (`Dat`) and linear
Datalog queries (`LDat`). -/
inductive Case where
  | Dat
  | LDat
  deriving DecidableEq

namespace Query

/-- `Q = (Σ, R)` is a Datalog query: `Σ` is a well-formed Datalog program and
`R ∈ idb(Σ)`. -/
def WellFormed (Q : Query) : Prop :=
  Q.program.WellFormed ∧ Q.answerPred ∈ Q.program.idb

/-- Membership of a query in the class `C`. -/
def InClass (Q : Query) : Case → Prop
  | .Dat => True
  | .LDat => Q.program.IsLinear

end Query

/-! ## Databases -/

/-- `dom(D)`: the constants occurring in the database `D`. -/
def dom (D : Finset Fact) : Set ℕ := {c | ∃ f ∈ D, c ∈ f.args}

/-- `base(D, Σ)`: facts over `sch(Σ)` whose constants are from `dom(D)`. -/
def InBase (prog : Program) (D : Finset Fact) (f : Fact) : Prop :=
  prog.FactOverSch f ∧ ∀ c ∈ f.args, c ∈ dom D

/-! ## Proof trees -/

/-- Finite rooted trees whose nodes are labelled by facts. The order of the children list
carries no meaning: trees are compared up to reordering of children (`PTree.Iso`), and the
proof-tree condition matches children with body atoms up to permutation. -/
inductive PTree where
  | node : Fact → List PTree → PTree

namespace PTree

/-- The label `λ(v)` of the root. -/
def label : PTree → Fact
  | .node a _ => a

/-- The children of the root. -/
def children : PTree → List PTree
  | .node _ cs => cs

/-- `IsSubtree T S`: `S = T[v]` for some node `v` of `T`. -/
inductive IsSubtree : PTree → PTree → Prop
  | refl (t : PTree) : IsSubtree t t
  | child (a : Fact) (cs : List PTree) (c t : PTree) :
      c ∈ cs → IsSubtree c t → IsSubtree (.node a cs) t

/-- Isomorphism `T ≈ T'` of labelled rooted trees: a label- and edge-preserving bijection
between their nodes, i.e. equal root labels and a bijective matching of the children into
pairwise isomorphic subtrees. -/
inductive Iso : PTree → PTree → Prop
  | node (a : Fact) (cs ds ds' : List PTree) :
      ds.Perm ds' → List.Forall₂ Iso cs ds' → Iso (.node a cs) (.node a ds)

/-- The labels of the leaves, one entry per leaf (so with multiplicities). -/
def leaves : PTree → List Fact
  | .node a [] => [a]
  | .node _ (c :: cs) => (c :: cs).attach.flatMap fun ⟨d, _⟩ => d.leaves

/-- `μ_T(α)`: the number of leaves of `T` labelled by `α`. -/
def leafCount (T : PTree) (α : Fact) : ℕ := T.leaves.count α

/-- Local conditions of Definition 2.1 at the root of a (sub)tree:
the label is in `base(D, Σ)`; a leaf is labelled by a fact of `D`; a node with `n ≥ 1`
children `u₁, …, uₙ` is justified by a rule `R₀(x̄₀) :– R₁(x̄₁), …, Rₙ(x̄ₙ)` of `Σ` and a
map `h` from variables to constants with `λ(v) = R₀(h(x̄₀))` and `λ(uᵢ) = Rᵢ(h(x̄ᵢ))`. -/
def LocalOK (prog : Program) (D : Finset Fact) (t : PTree) : Prop :=
  InBase prog D t.label ∧
  (t.children = [] → t.label ∈ D) ∧
  (t.children ≠ [] → ∃ r ∈ prog.rules, ∃ h : ℕ → ℕ,
      t.label = r.head.ground h ∧
      (t.children.map label).Perm (r.body.map (Atom.ground h)))

/-- Definition 2.1: `T` is a proof tree of `α` w.r.t. `D` and `Σ`. -/
def IsProofTree (prog : Program) (D : Finset Fact) (α : Fact) (T : PTree) : Prop :=
  T.label = α ∧ ∀ S, IsSubtree T S → LocalOK prog D S

/-- Definition 2.5: `T` is an unambiguous proof tree of `α` w.r.t. `D` and `Σ`:
any two nodes with the same label have isomorphic subtrees. -/
def IsUnambiguousProofTree (prog : Program) (D : Finset Fact) (α : Fact) (T : PTree) : Prop :=
  IsProofTree prog D α T ∧
  ∀ S₁ S₂, IsSubtree T S₁ → IsSubtree T S₂ → S₁.label = S₂.label → Iso S₁ S₂

end PTree

/-! ## The problems -/

/-- The fixed part: a class `C ∈ {Dat, LDat}` and a Datalog query `Q = (Σ, R)` from `C`. -/
structure Param where
  case : Case
  query : Query
  wf : query.WellFormed
  inClass : query.InClass case

/-- The case (class of queries) of a fixed part. -/
def caseOf (p : Param) : Case := p.case

/-- The measured input of `WhyMultiplicity_UN[Q]`: a database `D`, a tuple `t̄`, and a bag
`(D', μ)` given as the finite set of pairs `(α, k)` with `α ∈ D'` and `μ(α) = k`. -/
structure Instance where
  db : Finset Fact
  tuple : List ℕ
  bag : Finset (Fact × ℕ)

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def binLen (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a fact: its predicate name and its constants, each in binary, plus one
delimiter per symbol. -/
def Fact.size (f : Fact) : ℕ :=
  1 + binLen f.pred + (f.args.map fun c => 1 + binLen c).sum

/-- Size of an instance: total size of the facts of `D`, of the constants of `t̄`, and of the
pairs `(α, k)` of the bag, with `k` in binary. -/
def size (x : Instance) : ℕ :=
  (x.db.sum fun f => f.size) +
  (x.tuple.map fun c => 1 + binLen c).sum +
  (x.bag.sum fun p => 1 + p.1.size + binLen p.2)

/-- The input restrictions of the paper: `D` is a database over `edb(Σ)`,
`t̄ ∈ dom(D)^{ar(R)}`, and the pairs `(α, k)` describe a bag `(D', μ)` with `D' ⊆ D` and
`μ : D' → ℕ⁺` (a function with positive values). -/
def ValidInput (Q : Query) (x : Instance) : Prop :=
  (∀ f ∈ x.db, Q.program.FactOverEdb f) ∧
  x.tuple.length = Q.program.arity Q.answerPred ∧
  (∀ c ∈ x.tuple, c ∈ dom x.db) ∧
  (∀ p ∈ x.bag, p.1 ∈ x.db ∧ 0 < p.2) ∧
  (∀ p ∈ x.bag, ∀ q ∈ x.bag, p.1 = q.1 → p.2 = q.2)

/-- `bagsupport(T) = (D', μ)`: every leaf label of `T` is in `D'`, and each `α ∈ D'` labels
exactly `μ(α)` leaves of `T`. -/
def BagSupportEq (T : PTree) (bag : Finset (Fact × ℕ)) : Prop :=
  (∀ p ∈ bag, T.leafCount p.1 = p.2) ∧
  (∀ α, T.leafCount α ≠ 0 → ∃ k, (α, k) ∈ bag)

/-- `(D', μ) ∈ whymult_UN(t̄, D, Q)` (Definition 3.5 with `PT = UN`), on a valid input. -/
def IsYes (p : Param) (x : Instance) : Prop :=
  ValidInput p.query x ∧
  ∃ T : PTree,
    PTree.IsUnambiguousProofTree p.query.program x.db ⟨p.query.answerPred, x.tuple⟩ T ∧
    BagSupportEq T x.bag

end Problem
