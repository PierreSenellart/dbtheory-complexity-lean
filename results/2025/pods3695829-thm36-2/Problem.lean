import Mathlib

/-!
# WhyMultiplicity_NR[Q] for a fixed Datalog query Q

Definitions following Calautti, Livshits, Pieris, Schneider,
"Below and Above Why-Provenance for Datalog Queries" (PODS 2024), Sections 2–3.

For every Datalog query `Q = (Σ, R)` (the fixed part, `Param`), the decision problem
`WhyMultiplicity_NR[Q]` takes as input a database `D` over `edb(Σ)`, a tuple
`t̄ ∈ dom(D)^ar(R)` and a bag `(D', μ)` with `D' ⊆ D`, given as a set of pairs `(α, k)`
with `α ∈ D'` and `k` a positive integer in binary, and asks whether
`(D', μ) ∈ whymult_NR(t̄, D, Q)`, i.e. whether there is a non-recursive proof tree of
`R(t̄)` w.r.t. `D` and `Σ` whose bagsupport is `(D', μ)`.

Constants (the set `C`), variables (the set `V`) and predicate names are all modelled by
natural numbers.
-/

namespace Problem

/-! ## Syntax -/

/-- A constant-free relational atom `P(x₁, …, xₙ)` occurring in a rule: a predicate name and
a tuple of variables (variables are natural numbers). -/
structure RAtom where
  pred : ℕ
  vars : List ℕ
  deriving DecidableEq

/-- A Datalog rule `R₀(x̄₀) :- R₁(x̄₁), …, Rₙ(x̄ₙ)`. The body is a list: the order and the
repetitions of body atoms are kept (each body atom yields one child in a proof tree). -/
structure Rule where
  head : RAtom
  body : List RAtom
  deriving DecidableEq

/-- All atoms of a rule (head and body). -/
def Rule.atoms (σ : Rule) : List RAtom := σ.head :: σ.body

/-- A fact `P(c₁, …, cₙ)`: a predicate name and a tuple of constants (natural numbers). -/
structure Fact where
  pred : ℕ
  args : List ℕ
  deriving DecidableEq

/-- `R(h(x̄))`: the fact obtained from an atom by applying a map `h` from variables to
constants. -/
def RAtom.inst (h : ℕ → ℕ) (a : RAtom) : Fact := ⟨a.pred, a.vars.map h⟩

/-- A Datalog query `Q = (Σ, R)` with `Σ` an arbitrary (not necessarily linear) Datalog
program and `R` an intensional predicate of `Σ` (the class `Dat`).
The proof fields express that `Σ` is a well-formed Datalog program over a schema
(every rule has a nonempty body, every head variable occurs in the body, every predicate is
used with a single arity) and that `R ∈ idb(Σ)`. -/
structure Param where
  /-- The program `Σ` (a finite set of rules). -/
  program : Finset Rule
  /-- The answer predicate `R`. -/
  answer : ℕ
  body_nonempty : ∀ σ ∈ program, σ.body ≠ []
  safe : ∀ σ ∈ program, ∀ x ∈ σ.head.vars, ∃ a ∈ σ.body, x ∈ a.vars
  arity_consistent : ∀ σ ∈ program, ∀ τ ∈ program, ∀ a ∈ σ.atoms, ∀ b ∈ τ.atoms,
    a.pred = b.pred → a.vars.length = b.vars.length
  answer_idb : ∃ σ ∈ program, σ.head.pred = answer

/-- The predicate `p` occurs in `Σ` with arity `n` (by `arity_consistent`, the arity of
a predicate of `sch(Σ)` is unique). -/
def HasArity (Q : Param) (p n : ℕ) : Prop :=
  ∃ σ ∈ Q.program, ∃ a ∈ σ.atoms, a.pred = p ∧ a.vars.length = n

/-- `p ∈ idb(Σ)`: some rule of `Σ` has `p` in its head. -/
def IsIdb (Q : Param) (p : ℕ) : Prop := ∃ σ ∈ Q.program, σ.head.pred = p

/-- `p ∈ edb(Σ)`: `p` occurs in `Σ` but in no rule head. -/
def IsEdb (Q : Param) (p : ℕ) : Prop := (∃ n, HasArity Q p n) ∧ ¬ IsIdb Q p

/-- The fact `f` is over `sch(Σ)`: its predicate occurs in `Σ` and it has the right arity. -/
def OverSch (Q : Param) (f : Fact) : Prop := HasArity Q f.pred f.args.length

/-- The fact `f` is over `edb(Σ)`. -/
def OverEdb (Q : Param) (f : Fact) : Prop := IsEdb Q f.pred ∧ OverSch Q f

/-- The constant `c` belongs to the active domain `dom(D)`. -/
def InDom (D : Finset Fact) (c : ℕ) : Prop := ∃ g ∈ D, c ∈ g.args

/-- `f ∈ base(D, Σ)`: `f` is formed with a predicate of `sch(Σ)` and constants of `dom(D)`. -/
def InBase (Q : Param) (D : Finset Fact) (f : Fact) : Prop :=
  OverSch Q f ∧ ∀ c ∈ f.args, InDom D c

/-! ## Proof trees -/

/-- Finite labeled rooted trees whose nodes are labeled by facts. The children of a node are
listed in some order. -/
inductive PTree where
  | node : Fact → List PTree → PTree

/-- The label `λ(v)` of the root of a tree. -/
def PTree.label : PTree → Fact
  | .node a _ => a

mutual
/-- The list of labels of the leaves of a tree (with one entry per leaf). -/
def PTree.leaves : PTree → List Fact
  | .node a [] => [a]
  | .node _ (c :: cs) => PTree.leaves c ++ PTree.leavesList cs
/-- The concatenation of the leaf labels of a list of trees. -/
def PTree.leavesList : List PTree → List Fact
  | [] => []
  | c :: cs => PTree.leaves c ++ PTree.leavesList cs
end

/-- `Occurs b T`: some node of `T` (possibly its root) is labeled with `b`. -/
inductive Occurs : Fact → PTree → Prop
  | root (a : Fact) (cs : List PTree) : Occurs a (.node a cs)
  | child (b a : Fact) (cs : List PTree) (c : PTree) :
      c ∈ cs → Occurs b c → Occurs b (.node a cs)

/-- `IsProofTree Q D T`: `T` is a proof tree (of its root label) w.r.t. `D` and `Σ`
(Definition 2.1): every label lies in `base(D, Σ)`, every leaf is labeled by a fact of `D`,
and every node with `n ≥ 1` children is obtained by a rule of `Σ` with `n` body atoms and
a map `h` from variables to constants, the `i`-th child being labeled by the `i`-th body
atom under `h`. -/
inductive IsProofTree (Q : Param) (D : Finset Fact) : PTree → Prop
  | leaf (a : Fact) : InBase Q D a → a ∈ D → IsProofTree Q D (.node a [])
  | step (a : Fact) (cs : List PTree) (σ : Rule) (h : ℕ → ℕ) :
      InBase Q D a → cs ≠ [] → σ ∈ Q.program →
      a = σ.head.inst h → cs.map PTree.label = σ.body.map (RAtom.inst h) →
      (∀ c ∈ cs, IsProofTree Q D c) → IsProofTree Q D (.node a cs)

/-- `T` is non-recursive (Definition 2.3): no node has a proper descendant carrying the same
label. -/
inductive NonRecursive : PTree → Prop
  | node (a : Fact) (cs : List PTree) :
      (∀ c ∈ cs, ¬ Occurs a c) → (∀ c ∈ cs, NonRecursive c) → NonRecursive (.node a cs)

/-! ## The problem -/

/-- An input of `WhyMultiplicity_NR[Q]`: a database `D`, a tuple `t̄`, and the bag `(D', μ)`
given as a finite set of pairs `(α, k)` (with `D'` the set of first components and
`μ(α) = k`). -/
structure Instance where
  /-- The database `D`. -/
  db : Finset Fact
  /-- The tuple `t̄`. -/
  tuple : List ℕ
  /-- The bag `(D', μ)` as the set of pairs `(α, μ(α))`, `α ∈ D'`. -/
  bag : Finset (Fact × ℕ)

/-- Length of the binary representation of a natural number (at least one bit). -/
def numSize (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a fact: its predicate name and all its constants, written in binary. -/
def Fact.size (f : Fact) : ℕ := 1 + numSize f.pred + (f.args.map numSize).sum

/-- Size of an instance: the total size of the facts of `D`, of the constants of `t̄`, and of
the pairs `(α, k)` of the bag (with `k` in binary). -/
def size (I : Instance) : ℕ :=
  1 + (∑ f ∈ I.db, f.size) + (I.tuple.map numSize).sum +
    ∑ p ∈ I.bag, (p.1.size + numSize p.2)

/-- The input restrictions of the problem: `D` is a database over `edb(Σ)`,
`t̄ ∈ dom(D)^ar(R)`, and the bag is a map `μ : D' → ℕ⁺` with `D' ⊆ D`. -/
def WellFormed (Q : Param) (I : Instance) : Prop :=
  (∀ f ∈ I.db, OverEdb Q f) ∧
  HasArity Q Q.answer I.tuple.length ∧ (∀ c ∈ I.tuple, InDom I.db c) ∧
  (∀ p ∈ I.bag, p.1 ∈ I.db ∧ 0 < p.2) ∧
  (∀ p ∈ I.bag, ∀ q ∈ I.bag, p.1 = q.1 → p.2 = q.2)

/-- `bagsupport(T) = (D', μ)`: the leaf labels of `T` are exactly the facts of `D'`, and
each `α ∈ D'` labels exactly `μ(α)` leaves. -/
def BagSupportEq (T : PTree) (bag : Finset (Fact × ℕ)) : Prop :=
  (∀ α, α ∈ T.leaves ↔ ∃ k, (α, k) ∈ bag) ∧
  ∀ p ∈ bag, T.leaves.count p.1 = p.2

/-- `(D', μ) ∈ whymult_NR(t̄, D, Q)`: there is a non-recursive proof tree of `R(t̄)` w.r.t.
`D` and `Σ` whose bagsupport is `(D', μ)` (Definition 3.5 with `PT = NR`). -/
def InWhyMultNR (Q : Param) (I : Instance) : Prop :=
  ∃ T : PTree, IsProofTree Q I.db T ∧ T.label = ⟨Q.answer, I.tuple⟩ ∧
    NonRecursive T ∧ BagSupportEq T I.bag

/-- Yes-instances of `WhyMultiplicity_NR[Q]`: well-formed inputs whose bag belongs to the
whymultiplicity-provenance of `t̄` w.r.t. `D` and `Q` relative to non-recursive proof
trees. -/
def IsYes (Q : Param) (I : Instance) : Prop :=
  WellFormed Q I ∧ InWhyMultNR Q I

end Problem
