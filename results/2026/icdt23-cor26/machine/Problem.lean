import Mathlib

/-!
# Membership in `CQ¬_HT` (Oriol, ICDT 2026, Definition 3 / Corollary 26)

Input: a boolean conjunctive query `q` with (safe) base negated atoms.
Question: does `q` belong to `CQ¬_HT`, i.e. does it satisfy the Homomorphism
Theorem in the sense of Definition 3 of the paper?
-/

namespace Problem

/-- A term occurring in a query: a variable or a constant, both named by a natural number. -/
inductive Term where
  | var : ℕ → Term
  | const : ℕ → Term
  deriving DecidableEq

/-- An atom of a query: a predicate name applied to a list of terms.
The predicate of the atom is the pair (name, arity), the arity being the length of `args`. -/
structure Atom where
  pred : ℕ
  args : List Term
  deriving DecidableEq

/-- A boolean conjunctive query with base negation, `q() :- p₁ ∧ … ∧ pₘ ∧ ¬n₁ ∧ … ∧ ¬nₖ`:
`pos` lists the positive atoms `pᵢ`, `neg` lists the atoms `nⱼ` occurring negated. -/
structure Query where
  pos : List Atom
  neg : List Atom
  deriving DecidableEq

/-- A ground term of a database: a constant or a labelled null. -/
inductive GroundTerm where
  | const : ℕ → GroundTerm
  | null : ℕ → GroundTerm
  deriving DecidableEq

/-- A ground atom: a predicate name applied to a list of ground terms. -/
structure GroundAtom where
  pred : ℕ
  args : List GroundTerm
  deriving DecidableEq

/-- A database: a finite set of ground atoms. -/
abbrev Database := Finset GroundAtom

/-- The variables occurring in an atom. -/
def Atom.vars (a : Atom) : Set ℕ := {v | Term.var v ∈ a.args}

/-- Safe negation: every variable of a negated atom occurs in some positive atom of the query.
`CQ¬` is the class of boolean queries satisfying this condition. -/
def Query.Safe (q : Query) : Prop :=
  ∀ b ∈ q.neg, ∀ v ∈ b.vars, ∃ a ∈ q.pos, v ∈ a.vars

/-- Applying a ground substitution (variables ↦ ground terms) to a term; constants are fixed. -/
def Term.ground (σ : ℕ → GroundTerm) : Term → GroundTerm
  | .var v => σ v
  | .const c => .const c

/-- Applying a ground substitution to an atom. -/
def Atom.ground (σ : ℕ → GroundTerm) (a : Atom) : GroundAtom :=
  ⟨a.pred, a.args.map (Term.ground σ)⟩

/-- `D ⊨ q`: some ground substitution sends every positive atom of `q` into `D` and
no negated atom of `q` into `D`. -/
def Query.Holds (q : Query) (D : Database) : Prop :=
  ∃ σ : ℕ → GroundTerm,
    (∀ a ∈ q.pos, a.ground σ ∈ D) ∧ (∀ b ∈ q.neg, b.ground σ ∉ D)

/-- Query containment `q₁ ⊑ q₂`: every database in which `q₁` is true also makes `q₂` true. -/
def Contained (q₁ q₂ : Query) : Prop :=
  ∀ D : Database, q₁.Holds D → q₂.Holds D

/-- Applying a substitution (variables ↦ terms) to a term; constants are fixed. -/
def Term.subst (σ : ℕ → Term) : Term → Term
  | .var v => σ v
  | .const c => .const c

/-- Applying a substitution to an atom. -/
def Atom.subst (σ : ℕ → Term) (a : Atom) : Atom :=
  ⟨a.pred, a.args.map (Term.subst σ)⟩

/-- Homomorphism `q₂ ⇝ q₁` between queries with negation: a substitution mapping every
positive atom of `q₂` to a positive atom of `q₁` and every negated atom of `q₂` to a negated
atom of `q₁`. -/
def Hom (q₂ q₁ : Query) : Prop :=
  ∃ σ : ℕ → Term,
    (∀ a ∈ q₂.pos, a.subst σ ∈ q₁.pos) ∧ (∀ b ∈ q₂.neg, b.subst σ ∈ q₁.neg)

/-- The contradiction query `q_P() :- P(x) ∧ ¬P(x)` for the predicate with name `p` and
arity `n`, where `x` is a vector of `n` pairwise distinct variables. -/
def contradictionQuery (p n : ℕ) : Query :=
  let a : Atom := ⟨p, (List.range n).map Term.var⟩
  ⟨[a], [a]⟩

/-- Definition 3: `q₂ ∈ CQ¬_HT` iff `q₂ ∈ CQ¬` and, for every `q₁ ∈ CQ¬`,
`q₁ ⊑ q₂` holds iff `q₂ ⇝ q₁` or `q_P ⇝ q₁` for some contradiction query `q_P`. -/
def InCQHT (q₂ : Query) : Prop :=
  q₂.Safe ∧
    ∀ q₁ : Query, q₁.Safe →
      (Contained q₁ q₂ ↔ (Hom q₂ q₁ ∨ ∃ p n : ℕ, Hom (contradictionQuery p n) q₁))

/-- Instances: a boolean conjunctive query with negated atoms. -/
def Instance : Type := Query

/-- Length of the binary representation of a natural number (at least one bit). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a term: one symbol for its kind plus the binary length of its name. -/
def Term.size : Term → ℕ
  | .var v => 1 + bitLength v
  | .const c => 1 + bitLength c

/-- Size of an atom: binary length of its predicate name plus the sizes of its arguments. -/
def Atom.size (a : Atom) : ℕ := 1 + bitLength a.pred + (a.args.map Term.size).sum

/-- Size of an instance: total size of all positive and negated atoms of the query. -/
def size (q : Instance) : ℕ :=
  1 + ((Query.pos q).map Atom.size).sum + ((Query.neg q).map Atom.size).sum

/-- Yes-instances: queries that belong to `CQ¬_HT` (in particular, they have safe negation). -/
def IsYes (q : Instance) : Prop := InCQHT q

end Problem
