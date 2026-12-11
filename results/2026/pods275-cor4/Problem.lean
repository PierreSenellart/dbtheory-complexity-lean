import Mathlib

/-!
# The decision problem of Corollary 4

Marcinkowski, Ostropolski-Nalewaja, *Bag Semantics Query Containment:
The CQ vs. UCQ Case and Other Stories*.

Instance: two Boolean conjunctive queries `φ_s` and `φ_b` (with constants, among
them the two distinguished constants ♂ (Mars) and ♀ (Venus)).
Question: does `(φ_s ∨ φ_s) ≤^nt_∀ φ_b` hold, i.e. does
`(φ_s ∨ φ_s) ➋ D ≤ φ_b ➋ D` hold for every non-trivial finite structure `D`,
where `Φ ➋ D` is the bag-(set-)semantics value of the Boolean query `Φ` on `D`:
the number of homomorphisms for a CQ, and the sum of the disjuncts' values for a UCQ.
-/

namespace Problem

/-- A term of a query: a variable, an ordinary constant of the signature,
or one of the two distinguished constants ♂ (Mars) and ♀ (Venus). -/
inductive Term where
  | var : ℕ → Term
  | const : ℕ → Term
  | mars : Term
  | venus : Term
  deriving DecidableEq, Repr

/-- An atomic formula `R(t₁, …, t_k)`: a relation symbol (named by a natural number)
applied to a list of terms. The arity of the atom is the length of the list. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A Boolean conjunctive query: a conjunction of atoms, all of its variables being
implicitly existentially quantified. -/
abbrev CQ := List Atom

/-- The variables of a term. -/
def Term.vars : Term → Finset ℕ
  | .var x => {x}
  | _ => ∅

/-- `var(φ)`: the set of all variables occurring in the CQ `φ`. -/
def CQ.vars (φ : CQ) : Finset ℕ :=
  (φ.map fun a => (a.args.map Term.vars).foldr (· ∪ ·) ∅).foldr (· ∪ ·) ∅

/-- A finite relational structure with vertex set `V`: a finite set of facts
`R(v₁, …, v_k)` (pairs of a relation symbol and a tuple of vertices), together with
the interpretation of the constants of the signature, including ♂ and ♀. -/
structure Structure (V : Type) where
  facts : Finset (ℕ × List V)
  constVal : ℕ → V
  marsVal : V
  venusVal : V

/-- A structure is non-trivial if it satisfies `♂ ≠ ♀`. -/
def Structure.NonTrivial {V : Type} (D : Structure V) : Prop :=
  D.marsVal ≠ D.venusVal

/-- The value of a term in `D` under an assignment `g` of the variables. -/
def Term.eval {V : Type} (D : Structure V) (g : ℕ → V) : Term → V
  | .var x => g x
  | .const c => D.constVal c
  | .mars => D.marsVal
  | .venus => D.venusVal

/-- The assignment `g` maps every atom of `φ` to a fact of `D`. -/
def Satisfies {V : Type} (D : Structure V) (g : ℕ → V) (φ : CQ) : Prop :=
  ∀ a ∈ φ, (a.rel, a.args.map (Term.eval D g)) ∈ D.facts

/-- `Hom(φ, D)`: the functions `h : var(φ) → V(D)` that are homomorphisms from the
canonical structure of `φ` to `D` (constants being sent to their interpretation),
i.e. such that `h`, extended arbitrarily outside `var(φ)`, sends every atom of `φ`
to a fact of `D`. -/
def Hom {V : Type} (φ : CQ) (D : Structure V) : Set (φ.vars → V) :=
  {h | ∃ g : ℕ → V, (∀ x : φ.vars, g x = h x) ∧ Satisfies D g φ}

/-- `φ ➋ D = |Hom(φ, D)|`, the bag-semantics value of the Boolean CQ `φ` on `D`. -/
noncomputable def CQ.apply {V : Type} (φ : CQ) (D : Structure V) : ℕ :=
  Nat.card (Hom φ D)

/-- For a Boolean UCQ `Φ = ϕ₁ ∨ … ∨ ϕ_j` (given as the list of its disjuncts),
`Φ ➋ D = Σᵢ ϕᵢ ➋ D`. -/
noncomputable def UCQ.apply {V : Type} (Φ : List CQ) (D : Structure V) : ℕ :=
  (Φ.map fun φ => φ.apply D).sum

/-- An instance: the two Boolean CQs `φ_s` and `φ_b`. -/
structure Instance where
  phiS : CQ
  phiB : CQ
  deriving DecidableEq, Repr

/-- Size of a term: one symbol, plus the binary length of its index. -/
def Term.size : Term → ℕ
  | .var x => 1 + Nat.size x
  | .const c => 1 + Nat.size c
  | .mars => 1
  | .venus => 1

/-- Size of an atom: one symbol, the binary length of its relation symbol, and the
sizes of its arguments. -/
def Atom.size (a : Atom) : ℕ :=
  1 + Nat.size a.rel + (a.args.map Term.size).sum

/-- Size of a CQ: the total size of its atoms. -/
def CQ.size (φ : CQ) : ℕ :=
  (φ.map Atom.size).sum

/-- The size of an instance: the total size of the two queries. -/
def size (I : Instance) : ℕ :=
  I.phiS.size + I.phiB.size

/-- Yes-instances: `(φ_s ∨ φ_s) ≤^nt_∀ φ_b`, i.e. `(φ_s ∨ φ_s) ➋ D ≤ φ_b ➋ D` for every
non-trivial finite structure `D` (finite structures being taken, up to isomorphism, with
vertex set `Fin n`). -/
def IsYes (I : Instance) : Prop :=
  ∀ (n : ℕ) (D : Structure (Fin n)), D.NonTrivial →
    UCQ.apply [I.phiS, I.phiS] D ≤ I.phiB.apply D

end Problem
