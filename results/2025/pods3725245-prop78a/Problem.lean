import Mathlib

/-!
# The problem `RES_set(abcd|be|ef)`

Resilience in set semantics of the regular path query defined by the finite
language `L = abcd | be | ef`: given a (set) graph database `D` over the
alphabet `{a, b, c, d, e, f}` and a natural number `k`, decide whether
`RES_set(Q_L, D) ≤ k`, i.e. whether one can remove at most `k` facts from `D`
so that no `L`-walk remains.
-/

namespace Problem

/-- The alphabet `Σ = {a, b, c, d, e, f}` of the language `abcd | be | ef`. -/
inductive Letter
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

open Letter

/-- A fact (labeled edge) `v --x--> v'` of a graph database, written as the
triple `(v, x, v')` (tail, label, head). Nodes are natural numbers. -/
abbrev Fact : Type := ℕ × Letter × ℕ

/-- A (set) graph database: a finite set of `Σ`-labeled edges `D ⊆ V × Σ × V`. -/
abbrev Database : Type := Finset Fact

/-- The language `L = abcd | be | ef`, as the finite list of its words. -/
def lang : List (List Letter) :=
  [[a, b, c, d], [b, e], [e, f]]

/-- `HasWalkFrom D u w` holds iff `D` contains a walk starting at node `u`
labeled by the word `w`, i.e. a sequence of consecutive edges
`u = v₁ --w₁--> v₂ --w₂--> ⋯ --wₖ--> vₖ₊₁` of `D` (nodes and edges may repeat). -/
def HasWalkFrom (D : Database) : ℕ → List Letter → Prop
  | _, [] => True
  | u, x :: w => ∃ v : ℕ, (u, x, v) ∈ D ∧ HasWalkFrom D v w

/-- The Boolean regular path query `Q_L`: `D ⊨ Q_L` iff `D` contains an
`L`-walk, i.e. an `α`-walk for some word `α ∈ L`. -/
def Satisfies (D : Database) : Prop :=
  ∃ α ∈ lang, ∃ u : ℕ, HasWalkFrom D u α

/-- An instance of `RES_set(abcd|be|ef)`: a set graph database `D` and a
budget `k ∈ ℕ`. -/
structure Instance where
  db : Database
  k : ℕ

/-- Length of the binary representation of a natural number (with `0`
taking one bit). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an instance: for each fact, the binary lengths of its two nodes
plus one unit for its label (the alphabet is fixed), plus the binary length
of `k`. -/
def size (I : Instance) : ℕ :=
  (∑ x ∈ I.db, (bitLength x.1 + 1 + bitLength x.2.2)) + bitLength I.k

/-- Yes-instances: `RES_set(Q_L, D) ≤ k`, i.e. there is a contingency set
`D' ⊆ D` (one with `D \ D' ⊭ Q_L`) of cardinality at most `k`. -/
def IsYes (I : Instance) : Prop :=
  ∃ D' : Database, D' ⊆ I.db ∧ D'.card ≤ I.k ∧ ¬ Satisfies (I.db \ D')

end Problem
