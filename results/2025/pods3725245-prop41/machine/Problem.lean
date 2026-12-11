import Mathlib

/-!
# The resilience problem `RES_set(aa)`

Decision problem of Proposition 4.1 of "Resilience for Regular Path Queries:
Towards a Complexity Classification" (Amarilli, Gatterbauer, Makhija, Monet,
PODS 2025): given a (set) graph database `D` over the alphabet `{a}` and a
natural number `k`, decide whether `RES_set(Q_{aa}, D) ≤ k`.
-/

namespace Problem

/-- The alphabet `Σ = {a}` over which the language `aa` is taken. -/
inductive Letter : Type
  | a
  deriving DecidableEq, Repr

/-- A fact `v -c-> v'` of a graph database: (tail, label, head).
Domain elements (nodes) are natural numbers. -/
abbrev Fact : Type := ℕ × Letter × ℕ

/-- A (set) graph database on `Σ`: a finite set of `Σ`-labelled edges
`D ⊆ V × Σ × V`. -/
abbrev Database : Type := Finset Fact

/-- `WalkFrom D v α`: there is an `α`-walk in `D` starting at node `v`, i.e. a
sequence of consecutive edges `v = v₁ -a₁-> v₂, v₂ -a₂-> v₃, …, v_m -a_m-> v_{m+1}`
of `D` labelled by `α = a₁ ⋯ a_m` (nodes and edges need not be distinct). -/
def WalkFrom (D : Database) : ℕ → List Letter → Prop
  | _, [] => True
  | v, c :: α => ∃ v', (v, c, v') ∈ D ∧ WalkFrom D v' α

/-- `D` contains an `α`-walk (the empty word always labels the empty walk). -/
def HasWalk (D : Database) (α : List Letter) : Prop :=
  ∃ v, WalkFrom D v α

/-- The Boolean query `Q_L`: `D ⊨ Q_L` iff `D` contains an `L`-walk, i.e. an
`α`-walk for some word `α ∈ L`. -/
def Satisfies (L : Set (List Letter)) (D : Database) : Prop :=
  ∃ α ∈ L, HasWalk D α

/-- The language `aa = {aa}`. -/
def langAA : Set (List Letter) := {[Letter.a, Letter.a]}

/-- `RES_set(Q_L, D) ≤ k`: there is a cut (contingency set) `D' ⊆ D` with
`D \ D' ⊭ Q_L` and `|D'| ≤ k`. (If no cut exists the resilience is `+∞`, which
is not `≤ k`.) -/
def ResAtMost (L : Set (List Letter)) (D : Database) (k : ℕ) : Prop :=
  ∃ D' : Database, D' ⊆ D ∧ ¬ Satisfies L (D \ D') ∧ D'.card ≤ k

/-- An instance of `RES_set(aa)`: a database `D` and a bound `k ∈ ℕ`. -/
structure Instance : Type where
  /-- the facts of the database -/
  facts : Finset (ℕ × Letter × ℕ)
  /-- the bound on the number of facts to remove -/
  k : ℕ

/-- Size of an instance: for each fact, one unit (for the fact and its label)
plus the binary lengths of its two nodes; plus the binary length of `k`
(plus one). -/
def size (I : Instance) : ℕ :=
  (I.facts.sum fun f => 1 + Nat.size f.1 + Nat.size f.2.2) + Nat.size I.k + 1

/-- Yes-instances: `RES_set(Q_{aa}, D) ≤ k`. -/
def IsYes (I : Instance) : Prop :=
  ResAtMost langAA I.facts I.k

end Problem
