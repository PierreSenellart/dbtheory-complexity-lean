import Mathlib

/-!
# The resilience problem `RES_set(ab|bc|ca)`

Given a (set) graph database `D` over the alphabet `Σ = {a, b, c}` and a natural number `k`,
decide whether `RES_set(Q_L, D) ≤ k`, where `L = ab|bc|ca` and `Q_L` is the regular path query
(under walk semantics) that tests for the existence of an `L`-walk in `D`.
-/

namespace Problem

/-- The letters of the alphabet `Σ = {a, b, c}` on which the language `ab|bc|ca` is defined. -/
inductive Letter : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- Nodes of a graph database are natural numbers. -/
abbrev Node : Type := ℕ

/-- A fact (labeled edge) `v →ᵃ v'`, stored as the triple `(v, a, v')`: `v` is its tail,
`a` its label and `v'` its head. -/
abbrev Fact : Type := Node × Letter × Node

/-- A (set) graph database: a finite set `D ⊆ V × Σ × V` of labeled edges. -/
abbrev Database : Type := Finset Fact

/-- The tail of a fact. -/
def Fact.tail (e : Fact) : Node := e.1

/-- The label of a fact. -/
def Fact.label (e : Fact) : Letter := e.2.1

/-- The head of a fact. -/
def Fact.head (e : Fact) : Node := e.2.2

/-- A walk in `D`: a (possibly empty) sequence of facts of `D`, each one starting at the node
where the previous one ends. -/
def IsWalk (D : Database) (w : List Fact) : Prop :=
  (∀ e ∈ w, e ∈ D) ∧ w.IsChain (fun e e' => e.head = e'.tail)

/-- The word labeling a walk. -/
def walkLabel (w : List Fact) : List Letter := w.map Fact.label

/-- The Boolean query `Q_L` of a language `L ⊆ Σ*`: `D ⊨ Q_L` iff `D` contains an `L`-walk,
i.e., a walk labeled by some word of `L`. -/
def Satisfies (L : Set (List Letter)) (D : Database) : Prop :=
  ∃ w : List Fact, IsWalk D w ∧ walkLabel w ∈ L

/-- A contingency set of `D` for `Q_L`: a subset `D' ⊆ D` such that `D \ D' ⊭ Q_L`. -/
def IsContingencySet (L : Set (List Letter)) (D D' : Database) : Prop :=
  D' ⊆ D ∧ ¬ Satisfies L (D \ D')

/-- The set-semantics resilience `RES_set(Q_L, D)`: the minimum cardinality of a contingency set
of `D` for `Q_L`, with value `⊤ = +∞` when there is no contingency set. -/
noncomputable def resSet (L : Set (List Letter)) (D : Database) : ℕ∞ :=
  ⨅ (D' : Database) (_ : IsContingencySet L D D'), (D'.card : ℕ∞)

/-- The language `ab|bc|ca`. -/
def L : Set (List Letter) :=
  {[Letter.a, Letter.b], [Letter.b, Letter.c], [Letter.c, Letter.a]}

/-- An instance of `RES_set(ab|bc|ca)`: a graph database `D` and a natural number `k`. -/
structure Instance : Type where
  /-- The input graph database. -/
  db : Finset (ℕ × Letter × ℕ)
  /-- The bound `k ∈ ℕ` on the resilience. -/
  k : ℕ

/-- Length of the binary representation of a natural number (`1` for `0`). -/
def bitLength (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Size of an instance: each fact `(v, x, v')` costs the binary lengths of its two nodes plus
one unit for its label (the alphabet is fixed), and `k` costs its binary length. -/
def size (I : Instance) : ℕ :=
  bitLength I.k + ∑ e ∈ I.db, (bitLength e.1 + 1 + bitLength e.2.2)

/-- Yes-instances: those `(D, k)` with `RES_set(Q_{ab|bc|ca}, D) ≤ k`. -/
def IsYes (I : Instance) : Prop :=
  resSet L I.db ≤ (I.k : ℕ∞)

end Problem
