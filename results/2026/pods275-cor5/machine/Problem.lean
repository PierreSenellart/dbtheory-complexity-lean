import Mathlib

/-!
# Bag-semantics containment of Boolean CQ≠ with at most one inequality each

Formalization of the decision problem of Corollary 5 of
Marcinkowski, Ostropolski-Nalewaja, "Bag Semantics Query Containment:
The CQ vs. UCQ Case and Other Stories":

  Given Boolean conjunctive queries `γ_s` and `γ_b`, each with at most one
  inequality, does `γ_s ≤∀ γ_b` hold, i.e. is `γ_s ➋ D ≤ γ_b ➋ D` for every
  (finite) structure `D`, where `ϕ ➋ D = |Hom(ϕ, D)|` is the number of
  homomorphisms (bag-set semantics)?
-/

namespace Problem

/-- A term of a query: a variable or a constant, both named by natural numbers. -/
inductive Term where
  | var (x : ℕ)
  | const (c : ℕ)
  deriving DecidableEq, Repr

/-- An atomic formula `R(t₁, …, tₖ)`: a relation symbol (named by a natural number)
applied to a list of terms. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A Boolean conjunctive query with inequalities (CQ≠): a conjunction of atoms
and of inequalities `t ≠ t'` between terms. All variables are implicitly
existentially quantified. -/
structure CQ where
  atoms : List Atom
  ineqs : List (Term × Term)
  deriving DecidableEq, Repr

/-- The variables occurring in a term. -/
def Term.vars : Term → Finset ℕ
  | .var x => {x}
  | .const _ => ∅

/-- `var(ϕ)`: the set of all variables occurring in the query (in its atoms or in
its inequalities). -/
def CQ.vars (q : CQ) : Finset ℕ :=
  (q.atoms.foldr (fun a s => a.args.foldr (fun t s' => t.vars ∪ s') s) ∅) ∪
  (q.ineqs.foldr (fun p s => p.1.vars ∪ p.2.vars ∪ s) ∅)

/-- A finite relational structure with constants, with universe a finite set of
natural numbers. A fact is a relation symbol together with a tuple of elements.
Every constant symbol is interpreted by an element of the universe. -/
structure Struct where
  /-- the set of vertices `V(D)` -/
  dom : Finset ℕ
  /-- the atoms (facts) true in `D` -/
  facts : Finset (ℕ × List ℕ)
  /-- interpretation of constant symbols -/
  const : ℕ → ℕ
  facts_dom : ∀ f ∈ facts, ∀ e ∈ f.2, e ∈ dom
  const_dom : ∀ c, const c ∈ dom

/-- Value of a term under a valuation `g` of variables in the structure `D`. -/
def Term.eval (D : Struct) (g : ℕ → ℕ) : Term → ℕ
  | .var x => g x
  | .const c => D.const c

/-- The valuation `g` of variables satisfies all atoms and all inequalities of `q`
in `D`. -/
def CQ.Sat (q : CQ) (D : Struct) (g : ℕ → ℕ) : Prop :=
  (∀ a ∈ q.atoms, (a.rel, a.args.map (Term.eval D g)) ∈ D.facts) ∧
  (∀ p ∈ q.ineqs, Term.eval D g p.1 ≠ Term.eval D g p.2)

/-- Extension of a map `var(q) → V(D)` to a valuation of all variable names
(irrelevant default value outside `var(q)`). -/
noncomputable def extend (q : CQ) (D : Struct) (h : q.vars → D.dom) : ℕ → ℕ :=
  fun x => if hx : x ∈ q.vars then (h ⟨x, hx⟩ : ℕ) else 0

/-- `q ➋ D = |Hom(q, D)|`: the number of maps `h : var(q) → V(D)` that are
homomorphisms from the query into `D` (mapping every atom of `q` to a fact of `D`,
constants to their interpretations) and satisfy all inequalities of `q`. -/
noncomputable def CQ.count (q : CQ) (D : Struct) : ℕ :=
  Nat.card {h : q.vars → D.dom // q.Sat D (extend q D h)}

/-- Bag containment `γ_s ≤∀ γ_b`: `γ_s ➋ D ≤ γ_b ➋ D` for every structure `D`. -/
def BagContained (qs qb : CQ) : Prop :=
  ∀ D : Struct, qs.count D ≤ qb.count D

/-- An instance: the two Boolean CQ≠ `γ_s` (small) and `γ_b` (big). -/
structure Instance where
  small : CQ
  big : CQ
  deriving DecidableEq, Repr

/-- All atoms of the instance. -/
def Instance.atoms (I : Instance) : List Atom := I.small.atoms ++ I.big.atoms

/-- The instance is over a well-defined relational schema: every relation symbol
is used with a single arity throughout both queries. -/
def Instance.WellFormed (I : Instance) : Prop :=
  ∀ a ∈ I.atoms, ∀ b ∈ I.atoms, a.rel = b.rel → a.args.length = b.args.length

/-- Number of bits of the binary representation of a natural number
(at least one). -/
def bits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a term: one tag symbol plus the binary length of its name. -/
def Term.size : Term → ℕ
  | .var x => 1 + bits x
  | .const c => 1 + bits c

/-- Size of an atom: the relation symbol plus its arguments. -/
def Atom.size (a : Atom) : ℕ := bits a.rel + (a.args.map Term.size).sum

/-- Size of a query: total size of its atoms and of its inequalities
(each inequality counts one symbol plus its two terms), plus one. -/
def CQ.size (q : CQ) : ℕ :=
  1 + (q.atoms.map Atom.size).sum + (q.ineqs.map (fun p => 1 + p.1.size + p.2.size)).sum

/-- Size of an instance: sum of the sizes of the two queries. -/
def size (I : Instance) : ℕ := I.small.size + I.big.size

/-- Yes-instances: both queries have at most one inequality, the queries are over a
common well-defined schema, and `γ_s ≤∀ γ_b`. -/
def IsYes (I : Instance) : Prop :=
  I.small.ineqs.length ≤ 1 ∧ I.big.ineqs.length ≤ 1 ∧ I.WellFormed ∧
  BagContained I.small I.big

end Problem
