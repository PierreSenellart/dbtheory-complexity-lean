import Mathlib

/-!
# CQ¹¬_HT membership (Oriol, "Conjunctive Query Containment with Safe Negation and
TGD One-Boundedness", ICDT 2026)

The decision problem: given a boolean conjunctive query `q` with at most one safe negated
atom (a query of `CQ¹¬`), does `q` satisfy the Homomorphism Theorem (Definition 4 of the
paper), i.e. does `q` belong to the class `CQ¹¬_HT`?
-/

namespace Problem

/-- Terms that may occur in a query: variables and constants, both named by natural numbers. -/
inductive QTerm : Type
  | var : ℕ → QTerm
  | cst : ℕ → QTerm
  deriving DecidableEq, Repr

/-- Ground terms, i.e. the terms that may occur in a database: constants and labelled nulls,
both named by natural numbers. -/
inductive GTerm : Type
  | cst : ℕ → GTerm
  | null : ℕ → GTerm
  deriving DecidableEq, Repr

/-- An atom over terms of type `α`: a predicate name applied to a list of terms. The arity of
the predicate is the length of the list, so a predicate is identified by its name together with
its arity. -/
structure Atom (α : Type) : Type where
  pred : ℕ
  args : List α
  deriving DecidableEq, Repr

/-- A boolean conjunctive query with (possibly several) negated atoms, `q() :- p₁ ∧ … ∧ pₘ ∧
¬n₁ ∧ … ∧ ¬nₖ`: `pos` lists the positive atoms `pᵢ`, `neg` the atoms `nⱼ` that occur negated. -/
structure Query : Type where
  pos : List (Atom QTerm)
  neg : List (Atom QTerm)
  deriving DecidableEq, Repr

/-- A database: a finite set of ground atoms. -/
abbrev Database : Type := Finset (Atom GTerm)

/-- Applying a ground substitution (an assignment of ground terms to the variables) to a query
term; constants are left unchanged. -/
def QTerm.ground (σ : ℕ → GTerm) : QTerm → GTerm
  | .var v => σ v
  | .cst c => .cst c

/-- Applying a ground substitution to an atom of a query. -/
def Atom.ground (σ : ℕ → GTerm) (a : Atom QTerm) : Atom GTerm :=
  ⟨a.pred, a.args.map (QTerm.ground σ)⟩

/-- Applying a substitution of query terms for variables to a query term; constants are left
unchanged. -/
def QTerm.subst (σ : ℕ → QTerm) : QTerm → QTerm
  | .var v => σ v
  | .cst c => .cst c

/-- Applying a substitution of query terms for variables to an atom of a query. -/
def Atom.subst (σ : ℕ → QTerm) (a : Atom QTerm) : Atom QTerm :=
  ⟨a.pred, a.args.map (QTerm.subst σ)⟩

/-- `D ⊨ q`: there is a ground substitution `σ` with `p[σ] ∈ D` for every positive atom `p`
of `q` and `n[σ] ∉ D` for every negated atom `¬n` of `q`. -/
def Satisfies (D : Database) (q : Query) : Prop :=
  ∃ σ : ℕ → GTerm, (∀ p ∈ q.pos, p.ground σ ∈ D) ∧ (∀ n ∈ q.neg, n.ground σ ∉ D)

/-- Query containment `q₁ ⊑ q₂`: every database in which `q₁` is true also makes `q₂` true. -/
def Contained (q₁ q₂ : Query) : Prop :=
  ∀ D : Database, Satisfies D q₁ → Satisfies D q₂

/-- A homomorphism `q₂ ⇝ q₁`: a substitution `σ` mapping every positive atom of `q₂` to a
positive atom of `q₁`, and every negated atom of `q₂` to a negated atom of `q₁`. -/
def Hom (q₂ q₁ : Query) : Prop :=
  ∃ σ : ℕ → QTerm, (∀ p ∈ q₂.pos, p.subst σ ∈ q₁.pos) ∧ (∀ n ∈ q₂.neg, n.subst σ ∈ q₁.neg)

/-- Safe negation: every variable occurring in a negated atom also occurs in some positive
atom of the same query. -/
def Safe (q : Query) : Prop :=
  ∀ n ∈ q.neg, ∀ v : ℕ, QTerm.var v ∈ n.args → ∃ p ∈ q.pos, QTerm.var v ∈ p.args

/-- Membership in `CQ¹¬`: a boolean conjunctive query with safe negation and at most one
negated atom. -/
def InCQ1Neg (q : Query) : Prop :=
  Safe q ∧ q.neg.length ≤ 1

/-- The contradiction query `q_P() :- P(x) ∧ ¬P(x)` for the predicate with name `P` and arity
`k`, where `x` is a vector of `k` distinct variables. -/
def contradictionQuery (P k : ℕ) : Query :=
  let a : Atom QTerm := ⟨P, (List.range k).map QTerm.var⟩
  ⟨[a], [a]⟩

/-- Definition 4: a query `q₂ ∈ CQ¹¬` satisfies the Homomorphism Theorem iff for every
`q₁ ∈ CQ¹¬`, `q₁ ⊑ q₂` holds iff `q₂ ⇝ q₁` or `q_P ⇝ q₁` for some contradiction query `q_P`. -/
def SatisfiesHomTheorem (q₂ : Query) : Prop :=
  ∀ q₁ : Query, InCQ1Neg q₁ →
    (Contained q₁ q₂ ↔ (Hom q₂ q₁ ∨ ∃ P k : ℕ, Hom (contradictionQuery P k) q₁))

/-- Instances: a boolean conjunctive query with negated atoms. -/
def Instance : Type := Query

/-- Size of a term: a tag bit plus the binary length of its name. -/
def QTerm.size : QTerm → ℕ
  | .var v => 1 + Nat.size v
  | .cst c => 1 + Nat.size c

/-- Size of an atom: one unit, the binary length of the predicate name, and the sizes of its
arguments. -/
def Atom.size (a : Atom QTerm) : ℕ :=
  1 + Nat.size a.pred + (a.args.map QTerm.size).sum

/-- Size of an instance: one unit plus the sizes of all its positive and negated atoms. -/
def size (q : Instance) : ℕ :=
  1 + ((Query.pos q).map Atom.size).sum + ((Query.neg q).map Atom.size).sum

/-- Yes-instances: queries of `CQ¹¬` (safe, at most one negated atom) that belong to
`CQ¹¬_HT`, i.e. satisfy the Homomorphism Theorem in the sense of Definition 4. -/
def IsYes (q : Instance) : Prop :=
  InCQ1Neg q ∧ SatisfiesHomTheorem q

end Problem
