import Mathlib

/-!
# Uniform one-boundedness of full-deds

The decision problem: given a full disjunctive-embedded dependency (full-ded)
`t = p₁ ∧ … ∧ pₘ → n₁ ∨ … ∨ nₖ`, is `t` uniformly one-bounded
(Oriol, ICDT 2026, Definition 20)?
-/

namespace Problem

/-- A term of a dependency: a variable or a constant, both named by natural numbers. -/
inductive Term where
  | var : ℕ → Term
  | const : ℕ → Term
  deriving DecidableEq, Repr

/-- An atom of a dependency: a predicate name applied to a list of terms.
The arity of the predicate is the length of the list; atoms with the same name
but a different number of arguments are atoms of different predicates. -/
structure Atom where
  pred : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A dependency `∀x. ϕ(x) → ∨ᵢ Pᵢ(xᵢ)`, given by its left-hand side (a conjunction
of atoms, as a list) and its right-hand side (a disjunction of atoms, as a list).
An instance of the problem is such a dependency. -/
structure Instance where
  lhs : List Atom
  rhs : List Atom
  deriving DecidableEq, Repr

/-- A ground atom: a predicate name applied to a list of constants. -/
structure GAtom where
  pred : ℕ
  args : List ℕ
  deriving DecidableEq, Repr

/-- A database (and also a model): a finite set of ground atoms. -/
abbrev Database := Finset GAtom

/-- A ground substitution, mapping every variable to a constant. -/
abbrev Subst := ℕ → ℕ

/-- Applying a ground substitution to a term. -/
def Term.subst (σ : Subst) : Term → ℕ
  | .var v => σ v
  | .const c => c

/-- Applying a ground substitution to an atom, `a[σ]`. -/
def Atom.subst (σ : Subst) (a : Atom) : GAtom :=
  ⟨a.pred, a.args.map (Term.subst σ)⟩

/-- The variables occurring in an atom. -/
def Atom.vars (a : Atom) : List ℕ :=
  a.args.filterMap fun
    | .var v => some v
    | .const _ => none

/-- `t` is full: every variable of the right-hand side occurs in the left-hand side
(no existential variables). -/
def IsFull (t : Instance) : Prop :=
  ∀ b ∈ t.rhs, ∀ v ∈ b.vars, ∃ a ∈ t.lhs, v ∈ a.vars

/-- `t` is a ded: its right-hand side contains several (at least two distinct) atoms. -/
def IsDed (t : Instance) : Prop :=
  ∃ b₁ ∈ t.rhs, ∃ b₂ ∈ t.rhs, b₁ ≠ b₂

/-- `σ` is a homomorphism from `LHS(t)` to the database `D`, i.e. `D ⊨ LHS(t)[σ]`. -/
def LhsHolds (t : Instance) (D : Database) (σ : Subst) : Prop :=
  ∀ a ∈ t.lhs, a.subst σ ∈ D

/-- `D ⊨ t`: for every homomorphism `σ` from `LHS(t)` to `D`, some atom of
`RHS(t)[σ]` belongs to `D`. -/
def Satisfies (t : Instance) (D : Database) : Prop :=
  ∀ σ : Subst, LhsHolds t D σ → ∃ b ∈ t.rhs, b.subst σ ∈ D

/-- `M` is a model of the ontology `⟨{t}, D⟩`: there is a homomorphism from `D` to `M`
(for databases whose terms are constants, this is `D ⊆ M`) and `M ⊨ t`. -/
def IsModel (t : Instance) (D M : Database) : Prop :=
  D ⊆ M ∧ Satisfies t M

/-- `U` is a universal model set of `⟨{t}, D⟩`: a finite set of models such that
(1) every model `M'` admits a homomorphism from some member of `U`, and
(2) no member of `U` admits a homomorphism into a different member of `U`.
Homomorphisms between sets of ground atoms over constants are inclusions. -/
def IsUniversalModelSet (t : Instance) (D : Database) (U : Finset Database) : Prop :=
  (∀ M ∈ U, IsModel t D M) ∧
  (∀ M' : Database, IsModel t D M' → ∃ M ∈ U, M ⊆ M') ∧
  (∀ M₁ ∈ U, ∀ M₂ ∈ U, M₁ ⊆ M₂ → M₁ = M₂)

/-- The ground atom `a` is obtained from `D` in at most one chase step with `t`:
either `a ∈ D`, or there is a substitution `σ` with `D ⊨ LHS(t)[σ]` and `a ∈ RHS(t)[σ]`. -/
def ObtainedInOneStep (t : Instance) (D : Database) (a : GAtom) : Prop :=
  a ∈ D ∨ ∃ σ : Subst, LhsHolds t D σ ∧ ∃ b ∈ t.rhs, b.subst σ = a

/-- Definition 20: `t` is uniformly one-bounded iff for every database `D` and every
model `M` of the universal model set of `⟨t, D⟩`, every atom of `M` is obtained from `D`
in at most one chase step. -/
def UniformlyOneBounded (t : Instance) : Prop :=
  ∀ (D : Database) (U : Finset Database), IsUniversalModelSet t D U →
    ∀ M ∈ U, ∀ a ∈ M, ObtainedInOneStep t D a

/-- Size of a term: a tag plus the binary length of its index. -/
def Term.size : Term → ℕ
  | .var v => 1 + Nat.size v
  | .const c => 1 + Nat.size c

/-- Size of an atom: one symbol, the binary length of the predicate name,
and the sizes of its arguments. -/
def Atom.size (a : Atom) : ℕ :=
  1 + Nat.size a.pred + (a.args.map Term.size).sum

/-- Size of an instance: the total size of the atoms of both sides of the dependency. -/
def size (t : Instance) : ℕ :=
  1 + (t.lhs.map Atom.size).sum + (t.rhs.map Atom.size).sum

/-- Yes-instances: dependencies that are full-deds and are uniformly one-bounded. -/
def IsYes (t : Instance) : Prop :=
  IsFull t ∧ IsDed t ∧ UniformlyOneBounded t

end Problem
