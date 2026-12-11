# Notes on Problem.lean (MinNodeMaxFlow, Proposition 9)

## Source in the paper

- Section 4 (“Batch Relocation with Two Colors”) defines MinNodeMaxFlow: “Define an
  active node to be one with positive incoming and outgoing flow. We want to find a max
  flow […] such that the number of active nodes is minimized.”
- Appendix B (proof of Proposition 9) gives the decision version that the result is
  about: the input is “a flow network and a limit κ on the number of active nodes”, and
  the question is whether some max flow has at most κ active nodes (“whether the number of
  active nodes is at most κ”). The flow networks used there have edges of finite capacity
  (unit) and edges of infinite capacity.

## Correspondence of definitions

| Lean | Paper |
|---|---|
| `Edge`, `Instance` | a flow network (directed graph, source `s`, sink `t`, capacities, some of them infinite) plus the limit κ (App. B) |
| `WellFormed` | implicit well-formedness of a flow network (endpoints are nodes, `s ≠ t`) |
| `Flow`, `IsFlow` | a flow satisfying “the flow constraints”: capacity constraints and conservation |
| `inflow`, `outflow` | incoming / outgoing flow of a node |
| `value`, `IsMaxFlow` | value of a flow; “max flow” |
| `IsActive` | “active node: one with positive incoming and outgoing flow” |
| `IsYes` | there is a max flow whose number of active nodes is at most κ (App. B) |
| `size` | standard encoding size of the instance |

## Modeling choices

1. **Decision version.** The paper states MinNodeMaxFlow as an optimization problem;
   Appendix B uses the version with an extra input κ asking whether some maximum flow has
   *at most* κ active nodes. This is what `IsYes` encodes.
2. **General flow networks.** Proposition 9 concerns arbitrary flow networks (Appendix B
   takes “a flow network” as input and uses networks other than the specific `G''` of
   Section 4), so the instance is an arbitrary network rather than the `G''` built from a
   necklace. The value “m''” mentioned in Section 4 is just the max-flow value of `G''`
   and is not part of the general problem.
3. **Vertices** are `0, …, numNodes - 1`; the source and sink are given as indices.
   Edges are a list of triples `(u, v, c)`; flows are indexed by the position of an edge in
   the list. Parallel edges and self-loops are not forbidden. (Parallel edges behave like
   one edge with the summed capacity, and a self-loop can always carry zero flow, so they
   do not affect which instances are yes-instances.)
4. **Capacities** are natural numbers or infinite (`Option ℕ`, `none` = ∞). The paper’s
   networks use integer capacities (`−Δ(u)`, `Δ(u)`, 1) and infinite capacities.
5. **Flows are real-valued.** The paper explicitly considers fractional flows in
   Appendix B, so flows are functions from edges to `ℝ` (quantified in `IsYes`, not part of
   the instance). Feasibility: `0 ≤ f(e)`, `f(e) ≤ c(e)` when `c(e)` is finite, and
   conservation at every node other than `s` and `t`.
6. **Value** of a flow is the net flow out of the source (outflow minus inflow at `s`).
   A maximum flow is a feasible flow whose value is at least that of every feasible flow.
   If the maximum flow value is unbounded (an `s`–`t` path of infinite-capacity edges),
   no maximum flow exists and the instance is a no-instance.
7. **Active nodes.** Following the paper’s wording literally, any node (including `s` or `t`,
   should they have both positive incoming and positive outgoing flow) with positive
   total incoming and positive total outgoing flow is active. In networks where the source
   has no incoming and the sink no outgoing edges (as in all networks of the paper), the
   source and sink are never active. “At most κ active nodes” is expressed as: the set of
   active nodes is contained in some finite set of cardinality at most κ.
8. **Input conditions placed in `IsYes`.** An instance whose source or sink is not a
   vertex, whose source equals its sink, or with an edge endpoint that is not a vertex is
   not a flow network; such instances are no-instances (`WellFormed` is part of `IsYes`).
9. **Size.** `size` = number of nodes + Σ over edges of (binary lengths of both endpoints
   + one marker bit + binary length of the capacity if finite) + binary lengths of the
   source, the sink and κ. Every number is counted in binary (at least one bit), as the
   paper gives no unary encoding.
