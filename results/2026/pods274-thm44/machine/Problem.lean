import Mathlib

/-!
# Bag-Set Maximization Decision for a fixed non-hierarchical SJF-BCQ

Formalization of the family of decision problems of Theorem 4.4 of
"A Unifying Algorithm for Hierarchical Queries" (Abo Khamis, Comer, Kolaitis, Roy, Tannen):
for each fixed non-hierarchical self-join-free Boolean conjunctive query `Q`, the
Bag-Set Maximization Decision problem for `Q` (Definitions 4.1 and 4.2).

Conventions.
* Variables and domain values are natural numbers (`Dom = ℕ`, a countably infinite domain).
* A self-join-free BCQ is given by the list of the variable sets of its atoms; the relation
  symbol of the `i`-th atom is `i`. Self-join-freeness is thus built in: distinct atoms have
  distinct relation symbols.
* A tuple `x : X → Dom` over a finite variable set `X` is represented by its graph, a finite
  set of (variable, value) pairs, which is functional and whose set of first components is `X`.
* A fact `R_i(x)` is the pair `(i, graph of x)`; a (set) database is a finite set of facts.
-/

namespace Problem

/-- A self-join-free Boolean conjunctive query: the `i`-th entry of `atoms` is the set of
variables `X_i` of the atom `R_i(X_i)`, whose relation symbol is the index `i`. -/
structure Query where
  atoms : List (Finset ℕ)

namespace Query

/-- The atoms of `Q`, indexed by their relation symbols. -/
abbrev Atom (Q : Query) : Type := Fin Q.atoms.length

/-- The set of variables `X` of the atom `R(X)`. -/
def atomVars (Q : Query) (i : Q.Atom) : Finset ℕ := Q.atoms.get i

/-- `vars(Q)`: the set of all variables occurring in `Q`. -/
def vars (Q : Query) : Finset ℕ := Finset.univ.biUnion Q.atomVars

/-- `at(Y)`: the set of atoms of `Q` that contain the variable `Y`. -/
def atomsOf (Q : Query) (y : ℕ) : Finset Q.Atom :=
  Finset.univ.filter (fun i => y ∈ Q.atomVars i)

/-- `Q` is hierarchical: for every two variables `X`, `Y` of `Q`, either
`at(X) ⊆ at(Y)`, or `at(Y) ⊆ at(X)`, or `at(X) ∩ at(Y) = ∅`. -/
def IsHierarchical (Q : Query) : Prop :=
  ∀ x ∈ Q.vars, ∀ y ∈ Q.vars,
    Q.atomsOf x ⊆ Q.atomsOf y ∨ Q.atomsOf y ⊆ Q.atomsOf x ∨
      Disjoint (Q.atomsOf x) (Q.atomsOf y)

end Query

/-- `t` is (the graph of) a tuple over the variable set `X`, i.e. of a function `X → Dom`:
each variable of `X` gets exactly one value, and no other variable gets a value. -/
def IsTupleOver (t : Finset (ℕ × ℕ)) (X : Finset ℕ) : Prop :=
  t.image Prod.fst = X ∧ ∀ p ∈ t, ∀ q ∈ t, p.1 = q.1 → p = q

/-- The restriction `x(Y)` of a tuple `x` (given by its graph) to the variable set `Y`. -/
def restrict (t : Finset (ℕ × ℕ)) (Y : Finset ℕ) : Finset (ℕ × ℕ) :=
  t.filter (fun p => p.1 ∈ Y)

/-- A fact `R_i(x)`: the relation symbol `i` together with the graph of the tuple `x`. -/
abbrev Fact : Type := ℕ × Finset (ℕ × ℕ)

/-- A (set) database instance: a finite set of facts. -/
abbrev Database : Type := Finset Fact

/-- `f` is a fact over the schema `at(Q)`: it has the form `R(x)` with `R(X) ∈ at(Q)` and
`x ∈ Dom^X`. -/
def IsFactFor (Q : Query) (f : Fact) : Prop :=
  ∃ h : f.1 < Q.atoms.length, IsTupleOver f.2 (Q.atomVars ⟨f.1, h⟩)

/-- `D` is a database instance for `Q`, i.e. over the schema `at(Q)`. -/
def IsDatabaseFor (Q : Query) (D : Database) : Prop :=
  ∀ f ∈ D, IsFactFor Q f

/-- `w` (the graph of a tuple over `vars(Q)`) is a satisfying assignment of `Q` over `D`:
for every atom `R_i(X_i)` of `Q`, the fact `R_i(w(X_i))` belongs to `D`. -/
def IsSatisfyingAssignment (Q : Query) (D : Database) (w : Finset (ℕ × ℕ)) : Prop :=
  IsTupleOver w Q.vars ∧ ∀ i : Q.Atom, ((i : ℕ), restrict w (Q.atomVars i)) ∈ D

/-- `Q(D)` under bag-set semantics: the number of distinct satisfying assignments of `Q`
over `D`. -/
noncomputable def bagSetValue (Q : Query) (D : Database) : ℕ :=
  Set.ncard {w : Finset (ℕ × ℕ) | IsSatisfyingAssignment Q D w}

/-- `D'` is a valid repair of `D` with repair database `Dr` and budget `θ`:
`D ⊆ D' ⊆ D ∪ Dr` and `cost(D, D') = |D' \ D| ≤ θ`. -/
def IsValidRepair (D Dr : Database) (θ : ℕ) (D' : Database) : Prop :=
  D ⊆ D' ∧ D' ⊆ D ∪ Dr ∧ (D' \ D).card ≤ θ

/-- The fixed part of the input: a non-hierarchical self-join-free Boolean conjunctive
query. -/
def Param : Type := {Q : Query // ¬ Q.IsHierarchical}

/-- The measured part of the input: an input `(D, Dr, θ, τ)` of Bag-Set Maximization
Decision, with `D` the database to repair, `Dr` the repair database, `θ` the budget and
`τ` the target. -/
structure Instance where
  D : Database
  Dr : Database
  θ : ℕ
  τ : ℕ

/-- Length of the binary representation of a natural number (at least one digit). -/
def numBits (n : ℕ) : ℕ := max 1 (Nat.digits 2 n).length

/-- Encoding size of a fact `R_i(x)`: the relation symbol and every (variable, value) pair
of the tuple, each number in binary. -/
def factSize (f : Fact) : ℕ :=
  numBits f.1 + ∑ p ∈ f.2, (numBits p.1 + numBits p.2)

/-- Encoding size of a database: the sum of the sizes of its facts. -/
def databaseSize (D : Database) : ℕ := ∑ f ∈ D, factSize f

/-- Size of an instance `(D, Dr, θ, τ)`, with `θ` and `τ` in binary. -/
def size (I : Instance) : ℕ :=
  databaseSize I.D + databaseSize I.Dr + numBits I.θ + numBits I.τ

/-- Yes-instances of Bag-Set Maximization Decision for `Q`: `D` and `Dr` are database
instances for `Q`, and the maximum of `Q(D')` under bag-set semantics over all valid
repairs `D'` of `D` is at least `τ`, i.e. some valid repair `D'` has `Q(D') ≥ τ`. -/
def IsYes (P : Param) (I : Instance) : Prop :=
  IsDatabaseFor P.1 I.D ∧ IsDatabaseFor P.1 I.Dr ∧
    ∃ D' : Database, IsValidRepair I.D I.Dr I.θ D' ∧ I.τ ≤ bagSetValue P.1 D'

end Problem
