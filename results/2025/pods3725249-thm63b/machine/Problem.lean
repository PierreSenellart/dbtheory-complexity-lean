import Mathlib

/-!
# The problem `eval-#^fms_ACQ`

Given an acyclic conjunctive query `q`, a number `k` and a database `D`, compute
`#^fms_q(k, D)`, the number of minimal supports of `q` in `D` having exactly `k` facts
(Bienvenu, Figueira, Lafourcade, *Shapley Revisited: Tractable Responsibility Measures for
Query Answers*, PODS 2025, Section 5 and Theorem 6.3).

Constants, variables and relation names are all represented by natural numbers.
-/

namespace Problem

/-! ## Syntax: terms, atoms, facts, queries, databases -/

/-- A term: a variable or a constant (`Var` and `Const` are disjoint copies of `ℕ`). -/
inductive Term where
  | var (x : ℕ)
  | const (c : ℕ)
  deriving DecidableEq, Repr

/-- A relational atom `R(t₁, …, tₙ)`: a relation name and a tuple of terms. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A fact `R(c₁, …, cₙ)`: an atom containing only constants. -/
structure Fact where
  rel : ℕ
  args : List ℕ
  deriving DecidableEq, Repr

/-- A conjunctive query `∃ x̄ (α₁ ∧ ⋯ ∧ αₘ)`, given by the list of its atoms; the existentially
quantified variables are all the variables of the atoms (`x̄ = vars(φ)`). -/
abbrev CQ := List Atom

/-- A database: a finite set of facts. -/
abbrev Database := Finset Fact

/-- The variables occurring in a term. -/
def Term.vars : Term → Finset ℕ
  | .var x => {x}
  | .const _ => ∅

/-- `vars(α)`: the variables occurring in an atom. -/
def Atom.vars (a : Atom) : Finset ℕ :=
  (a.args.map Term.vars).foldr (· ∪ ·) ∅

/-- `atoms(q)`: the set of atoms of a CQ. -/
def CQ.atoms (q : CQ) : Finset Atom := q.toFinset

/-- `vars(q)`: the variables of a CQ. -/
def CQ.vars (q : CQ) : Finset ℕ := q.atoms.biUnion Atom.vars

/-- `const(D)`: the constants occurring in a database. -/
def Database.consts (D : Database) : Finset ℕ := D.biUnion fun f => f.args.toFinset

/-! ## Schema

A schema is a finite set of relation names, each with a positive arity. The query and the
database of an instance must be over a common schema: every relation name is used with a
single arity, and that arity is positive. -/

/-- The list of (relation name, arity) pairs used by the atoms of `q` and the facts of `D`. -/
def usedSignatures (q : CQ) (D : Database) : Finset (ℕ × ℕ) :=
  q.atoms.image (fun a => (a.rel, a.args.length)) ∪ D.image (fun f => (f.rel, f.args.length))

/-- `q` and `D` are over a common schema: each relation name has one arity, which is positive. -/
def OverCommonSchema (q : CQ) (D : Database) : Prop :=
  (∀ s ∈ usedSignatures q D, 0 < s.2) ∧
  (∀ s ∈ usedSignatures q D, ∀ s' ∈ usedSignatures q D, s.1 = s'.1 → s.2 = s'.2)

instance (q : CQ) (D : Database) : Decidable (OverCommonSchema q D) := by
  unfold OverCommonSchema; infer_instance

/-! ## Semantics of CQs -/

/-- Image of a term under a mapping `h` of the variables of `q`; constants are fixed. -/
def Term.image {q : CQ} {C : Finset ℕ} (h : {x // x ∈ q.vars} → {c // c ∈ C}) : Term → ℕ
  | .var x => if hx : x ∈ q.vars then (h ⟨x, hx⟩).1 else x
  | .const c => c

/-- Image `R(h(t̄))` of an atom under `h`. -/
def Atom.image {q : CQ} {C : Finset ℕ} (h : {x // x ∈ q.vars} → {c // c ∈ C}) (a : Atom) :
    Fact :=
  ⟨a.rel, a.args.map (Term.image h)⟩

/-- `D ⊨ q`: there is a homomorphism `h : term(q) → term(D)` that is the identity on the
constants of `q` and maps every atom `R(t̄)` of `q` to a fact `R(h(t̄))` of `D`. Since the
constants are fixed, `h` is determined by its values on `vars(q)`, which range over
`term(D) = const(D)`. -/
def Satisfies (D : Database) (q : CQ) : Prop :=
  ∃ h : {x // x ∈ q.vars} → {c // c ∈ D.consts}, ∀ a ∈ q.atoms, Atom.image h a ∈ D

instance (D : Database) (q : CQ) : Decidable (Satisfies D q) := by
  unfold Satisfies; infer_instance

/-! ## Minimal supports -/

/-- `S` is a minimal support for `q`: `S ⊨ q`, and `S` properly contains no other support. -/
def IsMinimalSupport (q : CQ) (S : Database) : Prop :=
  Satisfies S q ∧ ∀ S' : Database, S' ⊂ S → ¬ Satisfies S' q

instance (q : CQ) (S : Database) : Decidable (IsMinimalSupport q S) :=
  decidable_of_iff (Satisfies S q ∧ ∀ S' ∈ S.powerset, S' ⊂ S → ¬ Satisfies S' q) (by
    unfold IsMinimalSupport
    refine and_congr_right fun _ => ⟨fun h S' hS' => h S' (Finset.mem_powerset.2 hS'.subset) hS',
      fun h S' _ hS' => h S' hS'⟩)

/-- `MS_q(D)`: the set of minimal supports for `q` that are subsets of `D`. -/
def minimalSupports (q : CQ) (D : Database) : Finset Database :=
  D.powerset.filter (IsMinimalSupport q)

/-- `#^fms_q(k, D)`: the number of minimal supports of `q` in `D` having exactly `k` facts. -/
def countFixedSizeMS (q : CQ) (k : ℕ) (D : Database) : ℕ :=
  ((minimalSupports q D).filter (fun S => S.card = k)).card

/-! ## Acyclic conjunctive queries -/

/-- The vertex type of a join tree: the atoms of `q`. -/
abbrev AtomVertex (q : CQ) := {a // a ∈ q.atoms}

/-- `G` is a join tree for `q`: a tree whose vertices are `atoms(q)` such that, for vertices
`α, α', β`, `vars(α) ∩ vars(α') ⊆ vars(β)` whenever `β` lies on the (unique) simple path
between `α` and `α'`. -/
def IsJoinTree (q : CQ) (G : SimpleGraph (AtomVertex q)) : Prop :=
  G.IsTree ∧
    ∀ α α' β : AtomVertex q, ∀ p : G.Walk α α', p.IsPath → β ∈ p.support →
      α.1.vars ∩ α'.1.vars ⊆ β.1.vars

/-- A CQ is acyclic (an ACQ) if it has a join tree. -/
def IsAcyclic (q : CQ) : Prop := ∃ G : SimpleGraph (AtomVertex q), IsJoinTree q G

instance (q : CQ) (G : SimpleGraph (AtomVertex q)) [DecidableRel G.Adj] :
    Decidable (IsJoinTree q G) :=
  decidable_of_iff
    ((G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card (AtomVertex q)) ∧
      ∀ α α' β : AtomVertex q, ∀ p : G.Path α α', β ∈ p.1.support →
        α.1.vars ∩ α'.1.vars ⊆ β.1.vars) (by
    unfold IsJoinTree
    refine and_congr ?_ ⟨fun h α α' β p hp hβ => h α α' β ⟨p, hp⟩ hβ,
      fun h α α' β p hβ => h α α' β p.1 p.2 hβ⟩
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card])

instance (q : CQ) : Decidable (IsAcyclic q) :=
  decidable_of_iff
    (∃ T : Finset (Sym2 (AtomVertex q)), IsJoinTree q (SimpleGraph.fromEdgeSet (T : Set _))) (by
    classical
    unfold IsAcyclic
    refine ⟨fun ⟨T, hT⟩ => ⟨_, hT⟩, fun ⟨G, hG⟩ => ⟨G.edgeFinset, ?_⟩⟩
    rwa [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet])

/-! ## The problem -/

/-- An instance of `eval-#^fms_ACQ`: a query `q`, a number `k` and a database `D`.
The query is required to be acyclic and to be over the same schema as `D`. -/
structure Instance where
  query : CQ
  k : ℕ
  db : Database

/-- Length of the binary representation of a natural number (at least one digit). -/
def numSize (n : ℕ) : ℕ := max 1 n.size

/-- Size of a term: one digit for its kind, plus the binary length of its index. -/
def Term.size : Term → ℕ
  | .var x => 1 + numSize x
  | .const c => 1 + numSize c

/-- Size of an atom: its relation name plus its arguments. -/
def Atom.size (a : Atom) : ℕ := numSize a.rel + (a.args.map Term.size).sum

/-- Size of a fact: its relation name plus its arguments. -/
def Fact.size (f : Fact) : ℕ := numSize f.rel + (f.args.map numSize).sum

/-- Size of an instance: the binary length of `k` plus the total sizes of the atoms of the
query and of the facts of the database. -/
def size (i : Instance) : ℕ :=
  numSize i.k + (i.query.map Atom.size).sum + ∑ f ∈ i.db, f.size

/-- The answer: `#^fms_q(k, D)` when `q` is an ACQ over the same schema as `D`, and `0` on
inputs violating this condition. -/
def count (i : Instance) : ℕ :=
  if IsAcyclic i.query ∧ OverCommonSchema i.query i.db then
    countFixedSizeMS i.query i.k i.db
  else 0

end Problem
