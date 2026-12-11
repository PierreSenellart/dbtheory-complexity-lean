# Notes on `Problem.lean`: D-3GMOP (Theorem 3.13)

Theorem 3.13 says that D-3GMOP is NP-hard. D-3GMOP is the decision version of the
optimisation problem 3GMOP and is defined in Definition 3.12: given an input `(G, w)` of
3GMOP and a number `q ∈ ℚ>0`, decide whether some `P ∈ Sol(G, w)` has `w(G_P) ≥ q`.
`Problem.lean` formalises exactly this decision problem.

## Declarations and the paper's definitions they formalise

| Lean | Paper |
|---|---|
| `Instance` | An input `((G, w), q)` of D-3GMOP (Def. 3.12), encoded as in the first paragraph of Section 3.3: each edge weight is a pair `(n_e, d)` with one denominator `d` shared by all edges, and `q` is a pair `(n, d)`. |
| `bitLength`, `size` | The input size under the Section 3.3 conventions (numbers in binary). |
| `Vertex` | `V(G) = V₁(G) ∪ V₂(G)`, the bipartition from Section 2. |
| `edgeSet` | `E(G)`. An edge is a 2-element set with one endpoint in `V₁(G)` and one in `V₂(G)` (Section 2), so it is stored as a pair `(i, j)`. |
| `weight` | `w : E(G) → ℚ>0` (Section 2), giving `w(e) = n_e / d`. |
| `inducedEdges I Q` | `E(G_Q) = ⋃_{Y∈Q} E(G_Y)`, where `E(G_Y) = {e ∈ E(G) : e ⊆ Y}` (Def. 3.1). Using `{X}` gives `E(G_X)`. |
| `avgWeight` | The average weight `w(G')` (Def. 3.2): 0 if there are no edges, otherwise the sum of the weights divided by the number of edges. |
| `IsCompleteBlock` | Condition (1) of Def. 3.3: `G_X` is complete bipartite and `X` meets both `V₁(G)` and `V₂(G)`. |
| `InSol I P` | `P ∈ Sol(G, w)` (Def. 3.3), with conditions (1) and (2) written out literally. It does **not** use the characterisation in Theorem 3.7. Partitions are Mathlib `Finpartition`s, which match the paper's definition in Section 2: non-empty, pairwise disjoint blocks whose union is the whole set. |
| `IsValidInput` | The conditions for `(G, w)` to be an input of 3GMOP (Def. 3.5 together with Def. 3.12), plus `q ∈ ℚ>0` and the representation conditions. |
| `IsYes` | A yes-instance of D-3GMOP (Def. 3.12): the input is valid and there is `P ∈ Sol(G, w)` with `w(G_P) ≥ q`. |

## Modelling choices

1. **Nodes.** `V₁(G) = {0, …, n₁-1}` and `V₂(G) = {0, …, n₂-1}`, kept apart as `Sum.inl` and
   `Sum.inr`. The paper allows any finite node sets, so naming the nodes with numbers loses
   nothing. The bipartition is part of the input, as in the paper ("a bipartite graph is a
   graph whose vertex set is partitioned into `V₁(G)`, `V₂(G)`").
2. **Edges.** An edge is stored as a list entry `(i, j, a)`: it joins node `i` of `V₁(G)` to
   node `j` of `V₂(G)` and has weight `a / den`. The paper uses simple graphs, so `E(G)` is a
   set. To match that, the pairs `(i, j)` must be pairwise distinct; this condition is in
   `IsValidInput`.
3. **Weights and `q`.** These follow the representation fixed in Section 3.3: one common
   denominator `den` for all edge weights, and `q` given as `qNum / qDen`.
4. **Input restrictions go in `IsYes`.** The paper restricts which data count as inputs.
   Instead of building these restrictions into `Instance`, they are conditions in
   `IsValidInput`, which is part of `IsYes`. Data that break any of them is a no-instance.
   The conditions are:
   - every edge entry refers to existing nodes (`i < n₁`, `j < n₂`);
   - no edge is listed twice;
   - `den > 0`, and `0 < a ≤ den` for every edge, i.e. `0 < w(e) ≤ 1`;
   - `G` has no isolated node;
   - every node has degree at most 3 (Def. 3.12);
   - `qNum > 0` and `qDen > 0`, i.e. `q ∈ ℚ>0` with a well-formed representation.
5. **Comparing with `q`.** The comparison `w(G_P) ≥ q` is made exactly, in `ℚ`.
6. **Size.** The paper says only that numbers are written in binary. The size used here is:
   - one unit per node (`n₁ + n₂`), as for listing the vertex set;
   - for each edge entry, the binary lengths of `i`, `j` and the weight numerator;
   - the binary lengths of `den`, `qNum` and `qDen`.

   A binary length is `max 1 (Nat.size n)`, so `0` counts as one digit. Valid inputs have no
   isolated nodes, so `n₁ + n₂ ≤ 2·|E(G)|`. Counting nodes in unary therefore changes the size
   by at most a constant factor.
