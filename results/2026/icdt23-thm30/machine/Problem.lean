import Mathlib

/-!
# CQ¹¬_HT membership for queries with a bounded number of unifiable positive atoms

Formalization of the family of decision problems of Theorem 30 of
"CQ Containment with Safe Negation, and TGD One-Boundedness" (X. Oriol, ICDT 2026):

  given a boolean query `q ∈ CQ¹¬` such that the number of positive atoms that can
  unify with the negated atoms is bounded by `k`, decide whether `q ∈ CQ¹¬_HT`.

The bound `k` is the fixed part (`Param`); the query `q` is the measured part (`Instance`).
-/

namespace Problem

/-! ## Syntax: terms, atoms, queries -/

/-- A term occurring in a query: a variable or a constant, each identified by a natural
number (its name). -/
inductive Term where
  | var : ℕ → Term
  | const : ℕ → Term
  deriving DecidableEq, Repr

/-- An atom `P(t₁, …, tₙ)`: a predicate name together with its list of terms. A predicate is
a name together with an arity; the arity of the predicate of an atom is the length of
`args`, so atoms with the same name but different numbers of arguments use different
predicates. -/
structure Atom where
  pred : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A boolean conjunctive query with (base) negation, `q() :- p₁ ∧ … ∧ pₘ ∧ ¬n₁ ∧ … ∧ ¬nₗ`:
the set `pos` of its positive atoms and the set `neg` of the atoms occurring negated. -/
structure Query where
  pos : Finset Atom
  neg : Finset Atom
  deriving DecidableEq

/-- Application of a substitution (a map from variables to terms) to a term. -/
def Term.subst (σ : ℕ → Term) : Term → Term
  | .var v => σ v
  | .const c => .const c

/-- Application of a substitution to an atom. -/
def Atom.subst (σ : ℕ → Term) (a : Atom) : Atom :=
  ⟨a.pred, a.args.map (Term.subst σ)⟩

/-- Safe negation: every variable occurring in a negated atom also occurs in some positive
atom of the same query. -/
def Query.Safe (q : Query) : Prop :=
  ∀ b ∈ q.neg, ∀ v : ℕ, Term.var v ∈ b.args → ∃ a ∈ q.pos, Term.var v ∈ a.args

/-- Membership in `CQ¹¬`: a (safe) boolean query with at most one negated atom. -/
def Query.InCQ1 (q : Query) : Prop :=
  q.Safe ∧ q.neg.card ≤ 1

/-! ## Semantics: databases and query containment -/

/-- A ground term: a constant or a labelled null. -/
inductive GroundTerm where
  | const : ℕ → GroundTerm
  | null : ℕ → GroundTerm
  deriving DecidableEq, Repr

/-- A ground atom: a predicate name with a list of ground terms. -/
structure GroundAtom where
  pred : ℕ
  args : List GroundTerm
  deriving DecidableEq, Repr

/-- A database: a finite set of ground atoms. -/
abbrev Database := Finset GroundAtom

/-- Application of a ground substitution (variables to ground terms) to a term. -/
def Term.ground (σ : ℕ → GroundTerm) : Term → GroundTerm
  | .var v => σ v
  | .const c => .const c

/-- Application of a ground substitution to an atom. -/
def Atom.ground (σ : ℕ → GroundTerm) (a : Atom) : GroundAtom :=
  ⟨a.pred, a.args.map (Term.ground σ)⟩

/-- `D ⊨ q`: some ground substitution maps every positive atom of `q` into `D` and no
negated atom of `q` into `D`. -/
def Query.TrueIn (q : Query) (D : Database) : Prop :=
  ∃ σ : ℕ → GroundTerm, (∀ a ∈ q.pos, a.ground σ ∈ D) ∧ (∀ b ∈ q.neg, b.ground σ ∉ D)

/-- Query containment `q₁ ⊑ q₂`: every database in which `q₁` is true also makes `q₂` true. -/
def Contained (q₁ q₂ : Query) : Prop :=
  ∀ D : Database, q₁.TrueIn D → q₂.TrueIn D

/-- Homomorphism `q₂ ⇝ q₁` between queries with negation: a substitution mapping every
positive atom of `q₂` to a positive atom of `q₁` and every negated atom of `q₂` to a negated
atom of `q₁`. -/
def Hom (q₂ q₁ : Query) : Prop :=
  ∃ σ : ℕ → Term, (∀ a ∈ q₂.pos, a.subst σ ∈ q₁.pos) ∧ (∀ b ∈ q₂.neg, b.subst σ ∈ q₁.neg)

/-- The contradiction query `q_P() :- P(x₁, …, xₙ) ∧ ¬P(x₁, …, xₙ)` for the predicate with
name `p` and arity `n`, with `x₁, …, xₙ` pairwise distinct variables. -/
def contradictionQuery (p n : ℕ) : Query :=
  let a : Atom := ⟨p, (List.range n).map Term.var⟩
  ⟨{a}, {a}⟩

/-- Definition 4: a query `q₂ ∈ CQ¹¬` satisfies the Homomorphism Theorem (`q₂ ∈ CQ¹¬_HT`)
iff for every query `q₁ ∈ CQ¹¬`, `q₁ ⊑ q₂` holds exactly when `q₂ ⇝ q₁` or `q_P ⇝ q₁` for
some contradiction query `q_P`. -/
def Query.InCQ1HT (q₂ : Query) : Prop :=
  q₂.InCQ1 ∧
    ∀ q₁ : Query, q₁.InCQ1 →
      (Contained q₁ q₂ ↔ (Hom q₂ q₁ ∨ ∃ p n : ℕ, Hom (contradictionQuery p n) q₁))

/-- Two atoms can unify (the atoms being renamed apart): some instance of the first equals
some instance of the second. -/
def CanUnify (a b : Atom) : Prop :=
  ∃ σ τ : ℕ → Term, a.subst σ = b.subst τ

/-- The number of positive atoms of `q` that can unify with some negated atom of `q`. -/
noncomputable def Query.numUnifiable (q : Query) : ℕ :=
  {a : Atom | a ∈ q.pos ∧ ∃ b ∈ q.neg, CanUnify a b}.ncard

/-! ## The decision problems -/

/-- The fixed part of the input: the bound `k` on the number of positive atoms that can unify
with the negated atoms. -/
abbrev Param : Type := ℕ

/-- The measured part of the input: a boolean query with negation. -/
abbrev Instance : Type := Query

/-- Binary length of a natural number (at least one bit). -/
def numSize (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a term: one symbol plus the binary length of its name. -/
def Term.size : Term → ℕ
  | .var v => 1 + numSize v
  | .const c => 1 + numSize c

/-- Size of an atom: one symbol, the binary length of the predicate name, and the sizes of
its terms. -/
def Atom.size (a : Atom) : ℕ :=
  1 + numSize a.pred + (a.args.map Term.size).sum

/-- Size of an instance: the total size of its positive and negated atoms. -/
def size (q : Instance) : ℕ :=
  1 + q.pos.sum Atom.size + q.neg.sum Atom.size

/-- Yes-instances for the bound `k`: `q` is a query of `CQ¹¬` (safe, at most one negated
atom) in which at most `k` positive atoms can unify with the negated atoms, and `q` belongs
to `CQ¹¬_HT`. -/
def IsYes (k : Param) (q : Instance) : Prop :=
  q.InCQ1 ∧ q.numUnifiable ≤ k ∧ q.InCQ1HT

end Problem
