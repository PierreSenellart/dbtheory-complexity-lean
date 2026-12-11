import Mathlib

/-!
# The decision problem `Res_set(axb|cxd)`

Resilience in set semantics of the Boolean regular path query `Q_L` for the
language `L = axb | cxd` (Amarilli, Gatterbauer, Makhija, Monet, Muñoz,
"Resilience for Regular Path Queries: Towards a Complexity Classification",
Section 2 "Problem statement" and Section 4.4).

Input: a (set) graph database `D` over the alphabet `Σ = {a, x, b, c, d}` and a
natural number `k`. Question: is `RES_set(Q_L, D) ≤ k`, i.e. is there a set
`D' ⊆ D` of at most `k` facts such that `D \ D'` contains no `L`-walk?
-/

namespace Problem

/-- The alphabet `Σ = {a, x, b, c, d}` of the language `axb | cxd`. -/
inductive Letter
  | a
  | x
  | b
  | c
  | d
  deriving DecidableEq, Repr

/-- A fact (labeled edge) `v --ℓ--> v'` of a graph database, written as the
triple `(v, ℓ, v')` with `v` the tail and `v'` the head. Nodes are natural
numbers. -/
abbrev Fact : Type := ℕ × Letter × ℕ

/-- The tail `v` of the fact `v --ℓ--> v'`. -/
def Fact.tail (f : Fact) : ℕ := f.1

/-- The label `ℓ` of the fact `v --ℓ--> v'`. -/
def Fact.label (f : Fact) : Letter := f.2.1

/-- The head `v'` of the fact `v --ℓ--> v'`. -/
def Fact.head (f : Fact) : ℕ := f.2.2

/-- A graph database (set semantics): a finite set of facts `D ⊆ V × Σ × V`. -/
abbrev Database : Type := Finset Fact

/-- The language `L = axb | cxd`, as a set of words over `Σ`. -/
def L : Set (List Letter) :=
  {[Letter.a, Letter.x, Letter.b], [Letter.c, Letter.x, Letter.d]}

/-- A sequence of facts `e₁, …, e_m` is a walk in `D` if every `eᵢ` is a fact
of `D` and the head of each `eᵢ` is the tail of `eᵢ₊₁`. -/
def IsWalk (D : Database) (w : List Fact) : Prop :=
  (∀ f ∈ w, f ∈ D) ∧ w.IsChain (fun e f => e.head = f.tail)

/-- The word labeling a walk. -/
def walkLabel (w : List Fact) : List Letter := w.map Fact.label

/-- The Boolean RPQ `Q_L` for a language `Lang`: `D ⊨ Q_L` iff `D` contains
an `L`-walk, i.e. a walk whose label is a word of `L`. -/
def Satisfies (Lang : Set (List Letter)) (D : Database) : Prop :=
  ∃ w : List Fact, IsWalk D w ∧ walkLabel w ∈ Lang

/-- A contingency set of `D` for `Q_L`: a subset `D' ⊆ D` such that
`D \ D' ⊭ Q_L`. -/
def IsContingencySet (Lang : Set (List Letter)) (D D' : Database) : Prop :=
  D' ⊆ D ∧ ¬ Satisfies Lang (D \ D')

/-- An instance of `Res_set(axb|cxd)`: a database `D` and a threshold `k`. -/
structure Instance where
  /-- The input graph database. -/
  db : Database
  /-- The threshold `k ∈ ℕ`. -/
  k : ℕ

/-- Length of the binary representation of a natural number (at least `1`,
so that `0` is written with one bit). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an instance: each fact `v --ℓ--> v'` costs the binary lengths of
its two node identifiers plus one unit for its label (from the fixed
five-letter alphabet), and the threshold `k` is written in binary. -/
def size (I : Instance) : ℕ :=
  (∑ f ∈ I.db, (bitLength f.tail + 1 + bitLength f.head)) + bitLength I.k

/-- Yes-instances: `RES_set(Q_L, D) ≤ k`, i.e. there is a contingency set of
`D` for `Q_L` (with `L = axb | cxd`) of cardinality at most `k`. -/
def IsYes (I : Instance) : Prop :=
  ∃ D' : Database, IsContingencySet L I.db D' ∧ D'.card ≤ I.k

end Problem
