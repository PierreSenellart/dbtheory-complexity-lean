# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.2 of the paper ("it is NP-hard to decide if an FNN
N ∈ K(1, 1) computes a non-zero function") over the finite structures of the
DescriptiveComplexity library:

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is only stated. It is neither proved nor assumed. Everything
else is proved without `sorry` and without new axioms:
- the size identity `encoding_size`;
- faithfulness, `faithful`;
- the decoding, `decoding`.

`scripts/check.sh` prints `CHECK PASSED`.

## The vocabulary `Spec.L`

`Spec.L` is the abbreviation of `FirstOrder.Language.fnn`. That language is
declared with the library's `fo_language` command, and its predicates are
`FNNode`, `FNEdge`, and so on.

| Symbol | Arity | Meaning |
|---|---|---|
| `node x` | 1 | `x` is a node of the network |
| `edge x` | 1 | `x` is an edge, one element per entry of `Instance.edges` |
| `pos x` | 1 | `x` is a bit position |
| `src e u` | 2 | edge `e` starts at node `u` |
| `tgt e v` | 2 | edge `e` ends at node `v` |
| `le p q` | 2 | linear order on the bit positions, giving the place values |
| `neg x` | 1 | the numerator of the weight carried by `x` is negative |
| `num x p` | 2 | bit `p` of the absolute value of the numerator carried by `x` is 1 |
| `den x p` | 2 | bit `p` of the denominator carried by `x` is 1 |

A node carries its bias and an edge carries its weight. Both kinds of number are
written with the same three relations `neg`, `num` and `den`.

## The encoding (`Spec.encoding`, encoder `Spec.encRel`)

The universe of an instance `N` is

    Fin N.bias.length ⊕ Fin N.edges.length ⊕ Fin (Problem.size N)

It holds one element per node, one element per entry of the edge list, and
`Problem.size N` bit positions.

- **Nodes.** Node `k` is the element `Sum.inl k`. Its bias `N.bias[k]` is
  written on it. This includes the bias of the input node: the semantics ignores
  that bias, but `Problem.size` counts it (Problem.NOTES.md, item 5).
- **Edges.** Each list entry `e` of `N.edges` is its own element.
  - `src(e, u)` holds exactly when `u` is the node whose index is `e.src`. The
    same goes for `tgt`.
  - If an endpoint index is not a node index (`≥ numNodes`), the edge element
    has no source (or no target) at all. The original value is not kept,
    because such an instance is a no-instance anyway.
  - Two entries with the same pair of endpoints stay two distinct edge
    elements. So the duplicates that `Problem.WellFormed` forbids remain
    visible in the structure.
- **Positions.** Positions are `Fin (Problem.size N)`, ordered by index. Every
  number of the instance fits in that many bits. The bit size of a number
  (`bitLen`, which is at least `Nat.size`) is a summand of `Problem.size`, so the
  number is below `2 ^ Problem.size N`.
- **Weights.** A weight `num / den` is written as follows:
  - `neg` is set iff `num < 0`;
  - the bits of `|num|` (`Int.natAbs`) go in `num`, and the bits of `den` go in
    `den`, both through `Nat.testBit`;
  - the fraction is not reduced: numerator and denominator are encoded as
    given, like the size counts them.

**Size bounds.**
- The cardinality is `numNodes + edges.length + size`.
- `numNodes ≤ size`, since `size` has `numNodes` as a summand.
- `edges.length ≤ size`, since every edge contributes at least 1 to `size`.
- Hence `card ≤ 3 · (size + 1)` (`card_le`), and `size ≤ card` (`le_card`).

**Unary vs. binary.** The task asks for unary wherever the size bounds allow it.
In this instance type the only numbers are the numerators and denominators of
the weights and biases, and the endpoint indices of the edges.
- **Weights must be binary.** `Problem.size` counts weights in binary, as the
  paper does: ‖p/q‖ = ‖p‖ + ‖q‖ (Section 5). A unary weight would need a
  universe exponential in the size and break `card_le` (compare the library's
  `Encoding/UnaryBlowup.lean`).
- **Capping is not possible.** Capping a weight at a polynomial bound changes
  the function the network computes, and with it the answer. For example, take
  an output node `t` and a hidden node `h = ReLU(x)` joined to `t` by two paths
  of weights `2^k + 1` and `−2^k`, the second one through an identity-like
  hidden node. Then `f(x) = ReLU(x) ≠ 0`. Capping both magnitudes at a bound
  below `2^k` makes the two contributions cancel, and `f` becomes `0`. So the
  cap that the task allows does not apply.
- **The number of nodes is unary.** It is the number of node elements. The
  number of edges is likewise the number of edge elements.
- **Endpoint indices are not encoded as numbers.** They are references,
  represented by the `src`/`tgt` relations to node elements.

**Computability.** `encRel` is a plain `def`, and `scripts/CheckSpec.lean`
compiles it. A round trip was tested by hand during development (it is not part
of the files):
- encoding an instance, presenting it as a `FinPresentation` and decoding it
  gives back the instance;
- instances with parallel edges, an out-of-range endpoint or a zero
  denominator decode to `none`.

## The well-formedness sentence (`Spec.wfSentence`)

`wfSentence = shapeSentence ⊓ netSentence`. It is written with the library's
`fo%` syntax. `realize_wfSentence` proves that it means `WFProp = Shape ∧ NetOK`.

**`Shape`**: the structure looks like an encoded network.
- Every element is exactly one of a node, an edge or a position.
- `le` relates positions only, and is reflexive, transitive, antisymmetric and
  total on them.
- `src`/`tgt` go from an edge to a node.
- `neg` holds only of nodes and edges.
- `num`/`den` go from a node or edge to a position.

**`NetOK`**: the first-order part of `Problem.Instance.WellFormed`.
- Every edge has exactly one source and exactly one target. This corresponds to
  "every edge joins two existing nodes".
- Every node and every edge has a denominator bit set. This corresponds to
  "all denominators are non-zero".
- No two edges have the same source and the same target. This corresponds to
  "at most one edge per ordered pair".
- Exactly one node has no incoming edge (the input node).
- Exactly one node has no outgoing edge (the output node).
- No node has neither incoming nor outgoing edges. This corresponds to "no node
  is both a source and a sink".

**Acyclicity is not in `wfSentence`.** It is not first-order definable, so it
cannot be part of the sentence. It is a conjunct of `problem` instead. The
problem the statement is about is `wellFormed ⊓ problem`, and this conjunction
is the same whichever side holds acyclicity. The split only decides which
structures the decoder must handle: cyclic well-formed structures do decode, to
cyclic instances, which are no-instances on both sides.

All other conditions of `Problem.Instance.WellFormed` are first-order, so they
are in `wfSentence`. The task describes the sentence as cutting out the
structures that represent instances, and this split follows that reading.

## The problem (`Spec.problem`)

`problem` is `Holds A = Acyclic A ∧ ComputesNonZero A`. It follows
`Problem.lean` definition by definition.

- **Weights.** `weightOf x` is the weight carried by `x`:
  - its numerator is `±binNum le pos (num x)`, with the sign given by `neg x`;
  - its denominator is `binNum le pos (den x)`;
  - `binNum` is the library's binary reading: `∑ 2^rank` over the set bits,
    where the rank is the number of positions strictly below.

  `weightVal x` is `(weightOf x).toReal`, using `Problem.Weight.toReal`. So the
  arithmetic, including division by a zero denominator, is literally the
  concrete one.
- **Inputs and outputs.** `IsInput u` means no `tgt(e, u)`, and `IsOutput u`
  means no `src(e, u)`. They correspond to `IsSource` and `IsSink`.
- **Pre-activation.** `preact g u` is the weight of `u` plus a finite sum. The
  sum ranges over the pairs `(e, v)` with `edge e ∧ src(e, v) ∧ tgt(e, u)`, and
  adds `weightVal e * g v`. Summing over pairs, rather than over edges with a
  chosen source, keeps the definition total on every structure.
- **Evaluation.** `IsEvaluation x g` is the same system of equations as
  `Problem.Instance.IsEvaluation`, over the node elements.
- **Non-zero output.** `ComputesNonZero` holds if some real input `x` and some
  evaluation `g` make every output node non-zero.
- **Acyclicity.** `Acyclic` says the edge relation `Adj` has no cycle
  (`Relation.TransGen`).

Isomorphism invariance (`holds_of_equiv`) transports every ingredient along the
isomorphism. For `binNum` this uses the library's `binNum_equiv`.

## Faithfulness and decoding

**`Corr N A`.** Both proofs go through this structure, which matches an instance
with a structure:
- a bijection between node indices and node elements;
- a bijection between edge entries and edge elements;
- equal endpoints;
- equal weights, as `Problem.Weight`s.

**What `Corr` gives.** The lemmas on `Corr N A` give:
- `wellFormed_iff`: `N.WellFormed ↔ NetOK A ∧ Acyclic A`. This uses finiteness
  and the fact that denominator bits sit on positions.
- `computesNonZero_iff`: `N.ComputesNonZero ↔ ComputesNonZero A`, when all
  edges are in range.

**The encoding side.**
- `encCorr N` is a correspondence for every instance, well-formed or not.
- `shape_enc` shows that every encoded structure satisfies `Shape`.

Together these give `faithful`.

**The decoding side** (`Spec.decoding`, decoder `Spec.decode`).
- The decoder first decides `WFProp` by brute force over the presented table,
  and returns `none` if it fails.
- Otherwise:
  - node `k` is the `k`-th node element in increasing order, and its bias is
    the weight read from its bits;
  - every edge element, in increasing order, becomes an edge;
  - the endpoints of that edge are the indices (`List.findIdx`) of its unique
    source and target nodes, and its weight is read from its bits.
- The numbers are computed as `∑ 2^rank` over finite sets, which is the
  computable form of `binNum` (`bitsB_eq`).
- `decCorr` is the correspondence for well-formed presentations. Soundness
  follows from the `Corr` lemmas.
- Totality holds because `wellFormed` is `realize_wfSentence`, i.e. `WFProp`.

## Other choices

- **Bit positions are a separate sort.** They have their own order, instead of
  a linear order on the whole universe. Nothing in the problem needs an order
  on nodes or edges.
- **Sign and magnitude.** A numerator is a sign bit plus the binary magnitude,
  matching `Problem.intBits`. A presented structure may set `neg` with
  magnitude 0. That decodes to `-0 = 0` and is harmless.
- **More positions than needed.** The encoder uses `Problem.size N` positions
  rather than the exact maximal bit length. This keeps the size proofs simple.
  The well-formedness sentence does not constrain the number of positions, so
  extra positions with no bit set are allowed.
- **Typing constraints in `Shape`.** Shape includes typing constraints: `neg`,
  `num` and `den` only on nodes and edges, and `num`/`den` only towards
  positions. The decoder does not need them. They make `wellFormed` describe
  exactly the shape of encoded structures.
