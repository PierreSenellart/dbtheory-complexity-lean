import Mathlib

/-!
# 2-Orientability

Input: an undirected graph `G = (V, E)`.
Output: true if a total order `≤V` on `V` exists such that the length (number of
edges) of the longest path in the orientation `OG(G, ≤V)` is at most 2; false otherwise.

`OG(G, ≤V)` is the directed graph with nodes `V` and directed edges
`{(u, v) | {u, v} ∈ E, u ≤V v}`.
-/

namespace Problem

/-- An undirected graph given by its number of nodes `numNodes` (the nodes are
`0, 1, …, numNodes - 1`) and a list of edges, each edge `{u, v}` being written as a
pair `(u, v)` of node indices (in either order). -/
structure Instance where
  numNodes : ℕ
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Size of the standard encoding: one unit per node, and for each edge one unit plus
the binary lengths of its two endpoints. -/
def size (G : Instance) : ℕ :=
  G.numNodes + (G.edges.map (fun e => 1 + Nat.size e.1 + Nat.size e.2)).sum

/-- The input is a well-formed simple undirected graph: every edge joins two distinct
nodes among `0, …, numNodes - 1`. -/
def WellFormed (G : Instance) : Prop :=
  ∀ e ∈ G.edges, e.1 < G.numNodes ∧ e.2 < G.numNodes ∧ e.1 ≠ e.2

/-- `{u, v} ∈ E`: the nodes `u` and `v` are joined by an edge of `G`. -/
def Adj (G : Instance) (u v : Fin G.numNodes) : Prop :=
  ((u : ℕ), (v : ℕ)) ∈ G.edges ∨ ((v : ℕ), (u : ℕ)) ∈ G.edges

/-- The directed edges of the orientation `OG(G, ≤V)` for a relation `le` on the nodes:
`(u, v)` is a directed edge iff `{u, v} ∈ E` and `u ≤V v`. -/
def OGArc (G : Instance) (le : Fin G.numNodes → Fin G.numNodes → Prop)
    (u v : Fin G.numNodes) : Prop :=
  Adj G u v ∧ le u v

/-- A directed path of `OG(G, ≤V)`, given as its (nonempty) list of pairwise distinct
nodes, consecutive nodes being joined by a directed edge of `OG(G, ≤V)`. Its length
(number of edges) is the length of the list minus one. -/
def IsOGPath (G : Instance) (le : Fin G.numNodes → Fin G.numNodes → Prop)
    (p : List (Fin G.numNodes)) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain (OGArc G le)

/-- Yes-instances of 2-Orientability: the input is a well-formed simple undirected graph
and some total order `≤V` on its nodes makes every directed path of `OG(G, ≤V)` have
at most 2 edges. -/
def IsYes (G : Instance) : Prop :=
  WellFormed G ∧
    ∃ le : Fin G.numNodes → Fin G.numNodes → Prop, IsLinearOrder (Fin G.numNodes) le ∧
      ∀ p : List (Fin G.numNodes), IsOGPath G le p → p.length - 1 ≤ 2

end Problem
