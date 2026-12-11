import Mathlib

/-!
# The Conjunctive Query Finite Determinacy Problem (CQfDP)

Gogacz and Marcinkowski, "Red Spider Meets a Rainworm: Conjunctive Query Finite
Determinacy Is Undecidable" (PODS 2016), Introduction and Section 2.1.

An instance is a signature `Σ` (relation symbols with their arities, and
constants), a finite set `Q = {Q₁, …, Q_k}` of conjunctive queries over `Σ`, and
another conjunctive query `Q₀` over `Σ`. It is a yes-instance when `Q` finitely
determines `Q₀`: for any two finite structures `D₁`, `D₂` over `Σ` with
`Q(D₁) = Q(D₂)` for each `Q ∈ Q`, also `Q₀(D₁) = Q₀(D₂)`.

Elements of structures are natural numbers. A constant of `Σ` is itself a
natural number, and it denotes that same element in every structure.
-/

namespace Problem

/-- A signature `Σ`: relation symbol `i` (for `i < arities.length`) has arity
`arities[i]`; `constants` lists the constants of `Σ`, each one being the
element (a natural number) that it denotes. -/
structure Signature where
  arities : List ℕ
  constants : List ℕ
  deriving DecidableEq, Repr

/-- An argument of an atom of a conjunctive query: a variable or a constant. -/
inductive Term where
  | var : ℕ → Term
  | const : ℕ → Term
  deriving DecidableEq, Repr

/-- An atom `P(t₁, …, t_l)` of a conjunctive query: the index of the relation
symbol `P` in the signature, and the list of its arguments. -/
structure Atom where
  rel : ℕ
  args : List Term
  deriving DecidableEq, Repr

/-- A conjunctive query `Q(x̄) = ∃ȳ Ψ(ȳ, x̄)`: `free` is the tuple
`x̄ = x₁, …, x_l` of its free variables, and `atoms` is the list of the atoms of
the conjunction `Ψ`. Every variable that occurs in `atoms` and not in `free` is
existentially quantified. -/
structure CQ where
  free : List ℕ
  atoms : List Atom
  deriving DecidableEq, Repr

/-- An instance of CQfDP: a signature `Σ`, the set `Q = {Q₁, …, Q_k}` of
conjunctive queries (the views), given as a list, and the query `Q₀`. -/
structure Instance where
  sig : Signature
  views : List CQ
  query : CQ
  deriving DecidableEq, Repr

/-! ### Well-formedness of the input -/

/-- A term is over `Σ`: a constant argument must be a constant of `Σ`. -/
def Term.WellFormed (σ : Signature) : Term → Prop
  | .var _ => True
  | .const c => c ∈ σ.constants

/-- An atom is over `Σ`: its relation symbol belongs to `Σ`, it has as many
arguments as the arity of that symbol, and its arguments are over `Σ`. -/
def Atom.WellFormed (σ : Signature) (a : Atom) : Prop :=
  ∃ h : a.rel < σ.arities.length,
    a.args.length = σ.arities[a.rel] ∧ ∀ t ∈ a.args, t.WellFormed σ

/-- A conjunctive query is over `Σ`: its atoms are over `Σ`, and its free
variables `x₁, …, x_l` are pairwise distinct. -/
def CQ.WellFormed (σ : Signature) (q : CQ) : Prop :=
  q.free.Nodup ∧ ∀ a ∈ q.atoms, a.WellFormed σ

/-! ### Finite structures and views -/

/-- A finite relational structure: a finite set `Dom(D)` of elements and a
finite set of atoms, each atom being a relation symbol index together with the
tuple of its arguments. -/
structure Struct where
  dom : Finset ℕ
  facts : Finset (ℕ × List ℕ)

/-- A finite structure `D` over `Σ`: every atom uses a relation symbol of `Σ`
with the right number of arguments, all of them in `Dom(D)`, and every
constant of `Σ` belongs to `Dom(D)`. -/
def Struct.WellFormed (σ : Signature) (D : Struct) : Prop :=
  (∀ f ∈ D.facts, ∃ h : f.1 < σ.arities.length,
      f.2.length = σ.arities[f.1] ∧ ∀ x ∈ f.2, x ∈ D.dom) ∧
  ∀ c ∈ σ.constants, c ∈ D.dom

/-- Value of a term under an assignment `ν` of elements to variables; a
constant denotes itself. -/
def Term.eval (ν : ℕ → ℕ) : Term → ℕ
  | .var x => ν x
  | .const c => c

/-- The view `Q(D) = {ā : D ⊨ Q(ā)}` defined by the conjunctive query `Q` over
the structure `D`: the tuples `ā = a₁, …, a_l` of elements of `Dom(D)` such
that some assignment `ν` with `ν(xᵢ) = aᵢ` for each `i` sends every atom of
`Ψ` to an atom of `D`. -/
def view (q : CQ) (D : Struct) : Set (List ℕ) :=
  { a | ∃ ν : ℕ → ℕ, a = q.free.map ν ∧ (∀ x ∈ q.free, ν x ∈ D.dom) ∧
      ∀ at_ ∈ q.atoms, (at_.rel, at_.args.map (Term.eval ν)) ∈ D.facts }

/-- `Q` finitely determines `Q₀` (over `Σ`): for each two finite structures
`D₁`, `D₂` over `Σ` with `Q(D₁) = Q(D₂)` for each `Q ∈ Q`, also
`Q₀(D₁) = Q₀(D₂)`. -/
def FinitelyDetermines (σ : Signature) (Qs : List CQ) (Q₀ : CQ) : Prop :=
  ∀ D₁ D₂ : Struct, D₁.WellFormed σ → D₂.WellFormed σ →
    (∀ q ∈ Qs, view q D₁ = view q D₂) → view Q₀ D₁ = view Q₀ D₂

/-- Yes-instances of CQfDP: all queries are conjunctive queries over the
signature of the instance, and the views finitely determine the query. -/
def IsYes (I : Instance) : Prop :=
  (∀ q ∈ I.views, q.WellFormed I.sig) ∧ I.query.WellFormed I.sig ∧
    FinitelyDetermines I.sig I.views I.query

/-! ### Size -/

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def numSize (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a list of numbers: the binary length of each entry, plus one per
entry. -/
def listSize (l : List ℕ) : ℕ := (l.map fun n => numSize n + 1).sum + 1

def Term.size : Term → ℕ
  | .var x => numSize x + 1
  | .const c => numSize c + 1

def Atom.size (a : Atom) : ℕ := numSize a.rel + (a.args.map Term.size).sum + 1

def CQ.size (q : CQ) : ℕ := listSize q.free + (q.atoms.map Atom.size).sum + 1

def Signature.size (σ : Signature) : ℕ := listSize σ.arities + listSize σ.constants

/-- Size of an instance: the total number of symbols needed to write down the
signature (arities and constants) and all the queries, each number (variable,
constant, relation symbol, arity) counted by the length of its binary
representation. -/
def size (I : Instance) : ℕ :=
  I.sig.size + (I.views.map CQ.size).sum + I.query.size

end Problem
