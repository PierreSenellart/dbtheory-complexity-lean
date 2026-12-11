import Mathlib

/-!
# Non-zeroness of FNNs in `K(1, 1)`

The decision problem: given a feedforward neural network `N` with one input and one
output (ReLU activations on hidden nodes, linear output) and rational weights, does
`N` compute a non-zero function, i.e. is there `x ∈ ℝ` with `f^N(x) ≠ 0`?

An FNN is a directed acyclic graph with a bias on every non-input node and a weight on
every edge. The source nodes are the inputs, the sink nodes the outputs, all other
nodes are hidden. For `u` the input node, `f_u(x) = x`; for a hidden node `u` with
bias `b` and incoming edges `(v_j, u)` of weight `w_j`,
`f_u(x) = ReLU(b + ∑_j w_j f_{v_j}(x))`; output nodes are as hidden nodes without
`ReLU`. The network computes `f^N = f_out`.
-/

namespace Problem

/-- A rational number given by a numerator and a denominator; it denotes `num / den`.
A well-formed weight has `den ≠ 0` (checked in `WellFormed`). -/
structure Weight where
  num : ℤ
  den : ℕ
  deriving DecidableEq, Repr

/-- The real number denoted by a weight. -/
noncomputable def Weight.toReal (w : Weight) : ℝ := (w.num : ℝ) / (w.den : ℝ)

/-- A weighted edge from node `src` to node `tgt`. -/
structure Edge where
  src : ℕ
  tgt : ℕ
  weight : Weight
  deriving DecidableEq, Repr

/-- An FNN, encoded as data. Its nodes are `0, …, bias.length - 1`; `bias[u]` is the
bias of node `u` (the entry of the input node is not used, as input nodes carry no
bias); `edges` lists the edges with their weights. -/
structure Instance where
  bias : List Weight
  edges : List Edge
  deriving DecidableEq, Repr

namespace Instance

variable (N : Instance)

/-- The number of nodes. -/
def numNodes : ℕ := N.bias.length

/-- The edge relation of the underlying graph. -/
def Adj (u v : ℕ) : Prop := ∃ e ∈ N.edges, e.src = u ∧ e.tgt = v

/-- `u` is a source node (no incoming edge), i.e. an input node. -/
def IsSource (u : ℕ) : Prop := ∀ e ∈ N.edges, e.tgt ≠ u

/-- `u` is a sink node (no outgoing edge), i.e. an output node. -/
def IsSink (u : ℕ) : Prop := ∀ e ∈ N.edges, e.src ≠ u

/-- The instance encodes an FNN in `K(1, 1)`:
* all denominators are non-zero;
* every edge joins two existing nodes;
* there is at most one edge between any ordered pair of nodes (the edges form a
  relation and the weights a function on it);
* the graph is acyclic;
* there is exactly one source (input) node and exactly one sink (output) node;
* no node is both a source and a sink (inputs and outputs are distinct, so there is
  no isolated node). -/
def WellFormed : Prop :=
  (∀ w ∈ N.bias, w.den ≠ 0) ∧
  (∀ e ∈ N.edges, e.weight.den ≠ 0) ∧
  (∀ e ∈ N.edges, e.src < N.numNodes ∧ e.tgt < N.numNodes) ∧
  (N.edges.map fun e => (e.src, e.tgt)).Nodup ∧
  (∀ u, ¬ Relation.TransGen N.Adj u u) ∧
  (∃! s, s < N.numNodes ∧ N.IsSource s) ∧
  (∃! t, t < N.numNodes ∧ N.IsSink t) ∧
  (∀ u, u < N.numNodes → ¬ (N.IsSource u ∧ N.IsSink u))

/-- The bias of node `u`, as a real number. -/
noncomputable def biasOf (u : ℕ) : ℝ := (N.bias.getD u ⟨0, 1⟩).toReal

/-- The pre-activation of node `u` under the node valuation `g`:
`b(u) + ∑_{(v,u) ∈ E} w(v,u) · g(v)`. -/
noncomputable def preact (g : ℕ → ℝ) (u : ℕ) : ℝ :=
  N.biasOf u + ((N.edges.filter fun e => e.tgt = u).map
    fun e => e.weight.toReal * g e.src).sum

/-- `g` assigns to every node `u` the value `f_u(x)` of the network on input `x`:
the input node gets `x`, an output node gets its pre-activation, and a hidden node
gets the `ReLU` of its pre-activation. On a well-formed (acyclic) network this
valuation exists and is unique on the nodes. -/
def IsEvaluation (x : ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ u, u < N.numNodes →
    (N.IsSource u → g u = x) ∧
    (¬ N.IsSource u → N.IsSink u → g u = N.preact g u) ∧
    (¬ N.IsSource u → ¬ N.IsSink u → g u = max 0 (N.preact g u))

/-- `N` computes a non-zero function: for some real input `x`, the value at the
output node is non-zero. -/
def ComputesNonZero : Prop :=
  ∃ x : ℝ, ∃ g : ℕ → ℝ, N.IsEvaluation x g ∧
    ∀ t, t < N.numNodes → N.IsSink t → g t ≠ 0

end Instance

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def bitLen (n : ℕ) : ℕ := max (Nat.size n) 1

/-- Bits of an integer: sign bit plus binary length of its absolute value. -/
def intBits (z : ℤ) : ℕ := bitLen z.natAbs + 1

/-- Bits of a rational weight `p / q`: `‖p‖ + ‖q‖`. -/
def Weight.bits (w : Weight) : ℕ := intBits w.num + bitLen w.den

/-- Bits of an edge: both endpoints and the weight. -/
def Edge.bits (e : Edge) : ℕ := bitLen e.src + bitLen e.tgt + e.weight.bits

/-- Size of an instance: the number of nodes plus the binary size of all biases and of
all edges (endpoints and weights). -/
def size (N : Instance) : ℕ :=
  N.numNodes + (N.bias.map Weight.bits).sum + (N.edges.map Edge.bits).sum

/-- Yes-instances: well-formed encodings of FNNs in `K(1, 1)` that compute a non-zero
function. -/
def IsYes (N : Instance) : Prop := N.WellFormed ∧ N.ComputesNonZero

end Problem
