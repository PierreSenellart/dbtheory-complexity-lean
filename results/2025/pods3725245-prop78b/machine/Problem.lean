import Mathlib

/-!
# The resilience problem `RES_set(abcd|bef)`

The decision problem `RES_set(L)` for the fixed language `L = abcd | bef`
(Amarilli, Gatterbauer, Makhija, Monet, Muñoz, "Resilience for Regular Path
Queries: Towards a Complexity Classification"): given a (set) graph database `D`
and a natural number `k`, decide whether `RES_set(Q_L, D) ≤ k`, i.e. whether one
can remove at most `k` facts from `D` so that no `L`-walk remains.
-/

namespace Problem

/-- The alphabet `Σ = {a, b, c, d, e, f}`: the letters occurring in `abcd|bef`. -/
inductive Letter
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

open Letter

/-- The fixed language `L = abcd | bef`, a finite set of words over `Σ`. -/
def L : Set (List Letter) := {[a, b, c, d], [b, e, f]}

/-- A fact (labeled edge) `v -x-> v'` of a graph database, written `(v, x, v')`.
Nodes are natural numbers. -/
abbrev Fact := ℕ × Letter × ℕ

/-- A graph database: a finite set of facts `D ⊆ V × Σ × V`. -/
abbrev Database := Finset Fact

/-- `WalkFrom D v w`: the database `D` contains a walk starting at node `v`
labeled by the word `w`, i.e. a sequence of consecutive edges
`v = v₁ -a₁-> v₂, v₂ -a₂-> v₃, …, v_k -a_k-> v_{k+1}` of `D`, where
`w = a₁ ⋯ a_k`. Nodes and letters may repeat (walk semantics). -/
def WalkFrom (D : Database) : ℕ → List Letter → Prop
  | _, [] => True
  | v, x :: w => ∃ v' : ℕ, (v, x, v') ∈ D ∧ WalkFrom D v' w

/-- `D` contains an `α`-walk (from some node). -/
def HasWalk (D : Database) (α : List Letter) : Prop :=
  ∃ v : ℕ, WalkFrom D v α

/-- The Boolean RPQ `Q_L`: `D ⊨ Q_L` iff `D` contains an `L`-walk. -/
def Satisfies (D : Database) : Prop :=
  ∃ α ∈ L, HasWalk D α

/-- An instance of `RES_set(abcd|bef)`: a set graph database `D` over `Σ` and a
threshold `k ∈ ℕ`. -/
structure Instance where
  /-- The database. -/
  db : Database
  /-- The threshold. -/
  k : ℕ

/-- Length of the binary representation of a natural number (at least `1`). -/
def binLen (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of a fact `(v, x, v')`: the binary lengths of the two node identifiers
plus one unit for the label (the alphabet is fixed). -/
def factSize (t : Fact) : ℕ := binLen t.1 + 1 + binLen t.2.2

/-- Size of an instance: the total encoding length of the facts of the
database, plus one per fact as a separator, plus the binary length of `k`. -/
def size (I : Instance) : ℕ :=
  (∑ t ∈ I.db, (factSize t + 1)) + binLen I.k

/-- Yes-instances: `RES_set(Q_L, D) ≤ k`, i.e. there is a contingency set
`D' ⊆ D` with `|D'| ≤ k` such that `D \ D' ⊭ Q_L`. -/
def IsYes (I : Instance) : Prop :=
  ∃ D' : Database, D' ⊆ I.db ∧ D'.card ≤ I.k ∧ ¬ Satisfies (I.db \ D')

end Problem
