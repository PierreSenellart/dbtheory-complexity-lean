import Mathlib

/-!
# The decision problem MinNodeMaxFlow

A flow network is a directed multigraph on the vertices `0, …, numNodes - 1` with a
source and a sink; each edge carries either a finite natural-number capacity or an
infinite capacity. A node is *active* for a flow if it has positive incoming flow and
positive outgoing flow. The question is whether some maximum flow of the network has
at most `κ` active nodes.
-/

namespace Problem

/-- An edge `(u, v, c)` goes from `u` to `v`; its capacity is `c`, where `none`
stands for an infinite capacity and `some k` for the finite capacity `k`. -/
abbrev Edge := ℕ × ℕ × Option ℕ

/-- An instance of MinNodeMaxFlow: a flow network (vertices `0, …, numNodes - 1`,
a list of capacitated directed edges, a source and a sink) and a bound `κ` on the
number of active nodes. -/
structure Instance where
  numNodes : ℕ
  edges : List Edge
  source : ℕ
  sink : ℕ
  κ : ℕ
  deriving DecidableEq, Repr

/-- Length of the binary representation of a natural number (at least one bit). -/
def bitLength (x : ℕ) : ℕ := max 1 (Nat.size x)

/-- Encoding size of a capacity: one marker bit plus the binary length of a finite
capacity. -/
def capSize : Option ℕ → ℕ
  | none => 1
  | some c => 1 + bitLength c

/-- Encoding size of an edge. -/
def edgeSize (e : Edge) : ℕ := bitLength e.1 + bitLength e.2.1 + capSize e.2.2

/-- Size of an instance: the number of nodes, plus the encoding size of every edge
(endpoints and capacity in binary), plus the binary lengths of the source, the sink
and the bound `κ`. -/
def size (I : Instance) : ℕ :=
  I.numNodes + (I.edges.map edgeSize).sum + bitLength I.source + bitLength I.sink +
    bitLength I.κ

/-- The instance describes a well-formed flow network: all edge endpoints, the source
and the sink are vertices, and the source differs from the sink. -/
def WellFormed (I : Instance) : Prop :=
  I.source < I.numNodes ∧ I.sink < I.numNodes ∧ I.source ≠ I.sink ∧
    ∀ e ∈ I.edges, e.1 < I.numNodes ∧ e.2.1 < I.numNodes

/-- A flow assigns a real amount to each edge (edges are identified by their position
in the edge list). -/
abbrev Flow (I : Instance) := Fin I.edges.length → ℝ

/-- Total flow on the edges entering vertex `v`. -/
noncomputable def inflow (I : Instance) (f : Flow I) (v : ℕ) : ℝ :=
  ∑ i : Fin I.edges.length, if (I.edges.get i).2.1 = v then f i else 0

/-- Total flow on the edges leaving vertex `v`. -/
noncomputable def outflow (I : Instance) (f : Flow I) (v : ℕ) : ℝ :=
  ∑ i : Fin I.edges.length, if (I.edges.get i).1 = v then f i else 0

/-- A feasible flow: nonnegative on every edge, at most the capacity on every edge of
finite capacity, and conserved (inflow equals outflow) at every vertex other than the
source and the sink. -/
def IsFlow (I : Instance) (f : Flow I) : Prop :=
  (∀ i, 0 ≤ f i) ∧
  (∀ i, ∀ c : ℕ, (I.edges.get i).2.2 = some c → f i ≤ c) ∧
  (∀ v < I.numNodes, v ≠ I.source → v ≠ I.sink → inflow I f v = outflow I f v)

/-- The value of a flow: the net flow leaving the source. -/
noncomputable def value (I : Instance) (f : Flow I) : ℝ :=
  outflow I f I.source - inflow I f I.source

/-- A maximum flow: a feasible flow whose value is at least that of every feasible flow. -/
def IsMaxFlow (I : Instance) (f : Flow I) : Prop :=
  IsFlow I f ∧ ∀ g : Flow I, IsFlow I g → value I g ≤ value I f

/-- A vertex is active for a flow if it has positive incoming and positive outgoing flow. -/
def IsActive (I : Instance) (f : Flow I) (v : ℕ) : Prop :=
  0 < inflow I f v ∧ 0 < outflow I f v

/-- Yes-instances: the flow network is well formed and it has a maximum flow whose
number of active vertices is at most `κ`. -/
def IsYes (I : Instance) : Prop :=
  WellFormed I ∧
    ∃ f : Flow I, IsMaxFlow I f ∧
      ∃ A : Finset ℕ, A.card ≤ I.κ ∧ ∀ v < I.numNodes, IsActive I f v → v ∈ A

end Problem
