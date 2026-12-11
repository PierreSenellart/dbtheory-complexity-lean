# Notes on `Problem.lean`

The problem is the one in Theorem 6.2 of the paper (Section 6): *given an FNN
N ∈ K(1, 1), decide whether f^N(x) ≠ 0 for some x ∈ ℝ.* FNNs, the function f^N and
the class K(m, p) are defined in Section 3.1. The paper calls rational FNNs "rational
structures" and measures them by bit size (Section 5).

## Definitions and their counterparts in the paper

| Lean | Paper |
|---|---|
| `Weight`, `Weight.toReal` | A rational weight p/q (Section 5, "rational structures"). |
| `Edge` | An edge (v, u) ∈ E^N with its weight w^N(v, u) (Sections 3.1, 3.4). |
| `Instance` | An FNN as a weighted DAG `(V, E, In, Out, b, w)` (Sections 3.1, 3.4). |
| `Instance.numNodes` | \|V\|, the number of nodes. |
| `Instance.Adj` | The edge relation E^N. |
| `Instance.IsSource`, `Instance.IsSink` | Source nodes are the inputs, sink nodes the outputs (Section 3.1). |
| `Instance.WellFormed` | "N is an FNN in K(1, 1)": a DAG with exactly one input and one output, where inputs and outputs are distinct, i.e. there are no isolated nodes (Section 3.1). It also checks that the encoding is valid. |
| `Instance.biasOf`, `Instance.preact` | b(u) + Σ_j w_j f_{v_j}(x) over the incoming edges of u (Section 3.1). |
| `Instance.IsEvaluation` | The functions f_u^N, defined by induction on depth: an input node gets x_i, a hidden node gets ReLU(b + Σ w_j f_{v_j}), and an output node gets the same without ReLU (Section 3.1). |
| `Instance.ComputesNonZero` | "N computes a non-zero function, that is, f^N(x) ≠ 0 for some x ∈ ℝ" (Theorem 6.2). |
| `bitLen`, `intBits`, `Weight.bits`, `Edge.bits`, `size` | The bit size ‖A‖ of a rational structure (Section 5): O(\|A\| + Σ\|R^A\| + Σ ‖F^A(a)‖), with ‖p/q‖ = ‖p‖ + ‖q‖ and ‖n‖ the length of n in binary. |
| `IsYes` | `WellFormed ∧ ComputesNonZero`. |

## Modeling choices

1. **Weights are rational.** Section 3.1 allows real weights, but an instance has to
   be finite data, and the paper treats algorithmic questions only for rational
   structures (Section 5, footnote 4). The networks built in the proof of
   Theorem 6.2 use only integer weights. A rational is stored as a numerator
   `num : ℤ` and a denominator `den : ℕ` and stands for `num / den`. It need not be in
   reduced form. The size counts the bits of the numbers as given.
2. **Conditions are in `IsYes`, not in the instance type.** If an instance does not
   encode an FNN in K(1, 1), it is a no-instance. This covers each of the following:
   - a zero denominator;
   - an edge whose endpoint is out of range;
   - two edges with the same ordered pair of endpoints;
   - a cycle;
   - a number of sources or sinks other than one;
   - a node that is both a source and a sink.
3. **Nodes and edges.** The nodes are `0, …, bias.length − 1`. Edges are given as a
   list of `(src, tgt, weight)`. E is a relation and w is a function on it, so
   duplicate pairs are forbidden; they are not summed.
4. **Inputs and outputs are not stored.** By Section 3.1, the inputs are exactly the
   source nodes and the outputs exactly the sink nodes. With m = p = 1, the linear
   orders `In` and `Out` are trivial, so the input and output nodes follow from the
   graph.
5. **Input-node bias.** Input nodes have no bias. For simplicity every node has a bias
   entry in `bias`, and the entry of the input node is ignored in the semantics. It
   still counts toward `size`.
6. **Semantics as a system of equations.** The paper defines f_u^N by induction on
   depth. In Lean it is the predicate `IsEvaluation x g`: a valuation `g` of the nodes
   that satisfies the defining equation at every node. On an acyclic graph exactly one
   such valuation exists, and its values are the f_u^N(x). So
   "∃ g, IsEvaluation x g ∧ g(out) ≠ 0" says exactly that f^N(x) ≠ 0. The output
   condition is written "every sink t has g t ≠ 0", and `WellFormed` guarantees there
   is exactly one sink.
7. **The input x ranges over ℝ**, as in the theorem ("for some x ∈ ℝ").
8. **Size.** The size adds up:
   - the number of nodes;
   - the bit size of every bias;
   - for every edge, the binary lengths of both endpoints plus the bit size of its
     weight.

   An integer is counted as one sign bit plus the binary length of its absolute value.
   0 has binary length 1. The paper gives no number in unary.
