import Mathlib

/-!
# Bag-semantics containment of a Boolean UCQ in a Boolean CQ over non-trivial structures

Instances are pairs `(Φ_s, φ_b)` of a Boolean UCQ and a Boolean CQ, possibly mentioning
constants, among which the two distinguished constants `♂` (Mars) and `♀` (Venus).
The question is whether `Φ_s ≤∀^nt φ_b`, i.e. whether `Φ_s ➋ D ≤ φ_b ➋ D` for every finite
non-trivial structure `D` (one with `D ⊨ ♂ ≠ ♀`), where `φ ➋ D = |Hom(φ, D)|` and the value
of a UCQ is the sum of the values of its disjuncts.
-/

namespace Problem

/-- A term of a query: a (first-order, existentially quantified) variable, a constant of the
signature `Σ`, or one of the two distinguished constants `♂` (Mars) and `♀` (Venus). Variables
and constants of `Σ` are named by natural numbers. -/
inductive Term where
  | var (x : ℕ)
  | cnst (c : ℕ)
  | mars
  | venus
  deriving DecidableEq, Repr

/-- An atomic formula `P(t₁, …, tₙ)`: a relation symbol (named by a natural number) applied
to a list of terms. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A Boolean conjunctive query: the conjunction of its atoms, all variables being
existentially quantified. The empty list is the empty CQ. -/
abbrev CQ := List Atom

/-- A Boolean union of conjunctive queries: the disjunction of its disjuncts. -/
abbrev UCQ := List CQ

/-- An instance: the "small" Boolean UCQ `Φ_s` and the "big" Boolean CQ `φ_b`. -/
structure Instance where
  small : UCQ
  big : CQ
  deriving DecidableEq, Repr

/-- A finite relational structure over a signature containing the relation symbols (named by
natural numbers), the constants of `Σ` (named by natural numbers) and the constants `♂`, `♀`.
Constants are interpreted by arbitrary elements (not necessarily distinct), and a relation
symbol is interpreted as a set of tuples (lists) of elements. -/
structure Str where
  Dom : Type
  [finite : Finite Dom]
  cnst : ℕ → Dom
  mars : Dom
  venus : Dom
  rel : ℕ → List Dom → Prop

/-- Value of a term in a structure under an assignment `g` of the variables. -/
def Term.eval (D : Str) (g : ℕ → D.Dom) : Term → D.Dom
  | .var x => g x
  | .cnst c => D.cnst c
  | .mars => D.mars
  | .venus => D.venus

/-- `D, g ⊨ a` for an atom `a`. -/
def Atom.Holds (D : Str) (g : ℕ → D.Dom) (a : Atom) : Prop :=
  D.rel a.rel (a.args.map (Term.eval D g))

/-- `var(φ)`: the set of variables occurring in the CQ `φ`. -/
def CQ.vars (q : CQ) : Set ℕ :=
  {x | ∃ a ∈ q, Term.var x ∈ a.args}

/-- `h : var(φ) → D` is a homomorphism from `canonical structure(φ)` to `D`, i.e. every atom
of `φ` holds in `D` when its variables are replaced by their `h`-images and its constants by
their interpretations in `D`. (The values of `g` outside `var(φ)` are irrelevant.) -/
def CQ.IsHom (D : Str) (q : CQ) (h : q.vars → D.Dom) : Prop :=
  ∃ g : ℕ → D.Dom, (∀ x : q.vars, g x = h x) ∧ ∀ a ∈ q, a.Holds D g

/-- `φ ➋ D = |Hom(φ, D)|`, the number of homomorphisms from the CQ `φ` to `D`. -/
noncomputable def CQ.eval (D : Str) (q : CQ) : ℕ :=
  Nat.card {h : q.vars → D.Dom // q.IsHom D h}

/-- `Φ ➋ D = Σ_j ⟨φ_j ➋ D⟩` for a UCQ `Φ = ⋁_j φ_j`. -/
noncomputable def UCQ.eval (D : Str) (Φ : UCQ) : ℕ :=
  (Φ.map (CQ.eval D)).sum

/-- `D` is non-trivial: `D ⊨ ♂ ≠ ♀`. -/
def Str.NonTrivial (D : Str) : Prop :=
  D.mars ≠ D.venus

/-- All atoms occurring in the instance. -/
def Instance.atoms (I : Instance) : List Atom :=
  I.small.flatten ++ I.big

/-- The two queries are over a common relational signature: every relation symbol is used with
a single arity throughout the instance. -/
def Instance.WellFormed (I : Instance) : Prop :=
  ∀ a ∈ I.atoms, ∀ b ∈ I.atoms, a.rel = b.rel → a.args.length = b.args.length

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bitLength (n : ℕ) : ℕ :=
  max 1 n.size

/-- Size of a term: one symbol, plus the binary length of its index. -/
def Term.size : Term → ℕ
  | .var x => 1 + bitLength x
  | .cnst c => 1 + bitLength c
  | .mars => 1
  | .venus => 1

/-- Size of an atom: one symbol, the binary length of the relation name, and its terms. -/
def Atom.size (a : Atom) : ℕ :=
  1 + bitLength a.rel + (a.args.map Term.size).sum

/-- Size of a CQ: one symbol plus the sizes of its atoms. -/
def CQ.size (q : CQ) : ℕ :=
  1 + (q.map Atom.size).sum

/-- Size of an instance: the total size of the written-out queries `Φ_s` and `φ_b`. -/
def size (I : Instance) : ℕ :=
  1 + (I.small.map CQ.size).sum + CQ.size I.big

/-- Yes-instances: `Φ_s` is a UCQ (at least one disjunct), the two queries are over a common
signature, and `Φ_s ≤∀^nt φ_b`, i.e. `Φ_s ➋ D ≤ φ_b ➋ D` for every finite non-trivial
structure `D`. -/
def IsYes (I : Instance) : Prop :=
  I.small ≠ [] ∧ I.WellFormed ∧
    ∀ D : Str, D.NonTrivial → UCQ.eval D I.small ≤ CQ.eval D I.big

end Problem
