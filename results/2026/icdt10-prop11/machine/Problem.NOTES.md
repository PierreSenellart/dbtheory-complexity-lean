# Notes on Problem.lean

The problem is 2-Orientability, defined in Section 4 of the paper (just before
Proposition 11):

> 2-Orientability. input: an undirected graph G = (V, E).
> output: true if a total order ≤V on V exists such that the length of the longest
> path in OG(G, ≤V) is at most 2; false otherwise.

where OG(G, ≤V) is "the directed graph with nodes V and with the directed edges
{(u, v) | {u, v} ∈ E, u ≤V v}", and the length of a path is its number of edges.
The problem is a decision problem as stated, so no decision version had to be chosen.

## Definitions

- `Problem.Instance`: the undirected graph G = (V, E). V is `{0, …, numNodes - 1}`
  (in Lean, `Fin numNodes`); E is given as a list of pairs of natural numbers, the pair
  `(u, v)` standing for the edge {u, v}.
- `Problem.size`: `numNodes` plus, for each listed edge, 1 plus the binary lengths
  (`Nat.size`) of its two endpoints. Up to constant factors, this is the usual size
  |V| + |E| of a graph, with node names in binary.
- `Problem.WellFormed` (auxiliary): every listed edge joins two *distinct* nodes that
  are both below `numNodes`.
- `Problem.Adj` (auxiliary): {u, v} ∈ E, meaning `(u, v)` or `(v, u)` is in the list.
- `Problem.OGArc` (auxiliary): the directed edges of OG(G, ≤V), namely `(u, v)` with
  {u, v} ∈ E and u ≤V v. This is exactly the paper's definition.
- `Problem.IsOGPath` (auxiliary): a directed path in OG(G, ≤V), given as a nonempty
  list of pairwise distinct nodes in which each consecutive pair is a directed edge.
  Its length (number of edges) is `p.length - 1`.
- `Problem.IsYes`: G is well-formed, and there is a total order ≤V on V (a relation
  `le` on `Fin numNodes` satisfying `IsLinearOrder`) such that every directed path in
  OG(G, ≤V) has at most 2 edges. This is the same as saying that the longest path has
  length at most 2.

## Modeling choices

- **Restriction moved into `IsYes`.** The paper takes undirected graphs as input. A raw
  `Instance` can list an endpoint ≥ `numNodes`, or a self-loop `(u, u)`. Such inputs
  are not undirected graphs in the usual sense (edges are 2-element sets {u, v}), so
  `IsYes` requires `WellFormed`, and any input that violates it is a no-instance.
- **Edge representation.** Edges are unordered: `(u, v)` and `(v, u)` stand for the
  same edge. Repeated entries in the list are allowed and have no effect, since E is a
  set.
- **Total order.** The paper does not say how ≤V is represented. It is quantified over
  as an arbitrary relation on the node set that is a linear order (reflexive,
  transitive, antisymmetric, total).
- **Paths.** "Path" is read as a directed path with pairwise distinct nodes, and its
  length is its number of edges, as the paper says. Every directed edge (u, v) of
  OG(G, ≤V) has u ≠ v, because there are no self-loops, and u ≤V v. So OG(G, ≤V) is
  acyclic, and its directed walks are the same as its directed paths. Requiring
  distinct nodes therefore changes nothing.
- **"Longest path at most 2"** is stated as "every directed path has at most 2 edges".
  These are equivalent because the graph is finite.
- **Size.** The paper gives no encoding. Each node counts as one unit, since the node
  set has to be listed. Each edge counts as one unit plus the binary lengths of its
  two endpoint names.
