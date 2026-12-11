# Notes on Spec.lean

The statement is Proposition 11 of the paper, "2-Orientability is NP-hard":

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

It is stated, not proved and not assumed. Everything else in `Spec.lean` is proved
without `sorry` and uses only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Vocabulary (`Spec.L`)

`Spec.L` is the relational language `FirstOrder.Language.incGraph`. It is declared
with the library's `fo_language` command and has three symbols:

| symbol | arity | meaning |
| --- | --- | --- |
| `node` (`igNode`) | 1 | the element is a node of the graph |
| `edge` (`igEdge`) | 1 | the element stands for one entry of the edge list |
| `inc` (`igInc`)   | 2 | `inc e v`: the edge element `e` has the node `v` as an endpoint |

So a graph is represented by its **incidence structure**, not by a binary adjacency
relation between nodes. This choice lets the structure represent a malformed edge
list (an endpoint out of range, or a self-loop). Such an edge becomes an edge
element with fewer than two incident nodes, and the well-formedness sentence rejects
it (see below). An adjacency relation between nodes cannot represent an endpoint
that is not a node.

## The encoding (`Spec.encoding`)

For an instance `G = ⟨numNodes, edges⟩` the universe is

    Univ G = Fin numNodes ⊕ Fin edges.length ⊕ Fin (padCount G)

where `padCount G = Σ_{(a,b) ∈ edges} (Nat.size a + Nat.size b)`.

- **Node elements** `inl v`, one for each node `v < numNodes`, satisfy `node`.
  The node count is therefore written in unary, as the size of the set marked by
  `node`.
- **Edge elements** `inr (inl k)`, one for each *position* `k` of the edge list,
  satisfy `edge`. Repeated entries of the list give distinct edge elements. This is
  harmless because the semantics only asks whether *some* edge element joins two
  nodes.
- `inc (inr (inl k)) (inl v)` holds iff `v` is the first or the second component of
  the `k`-th listed pair. An endpoint `≥ numNodes` has no node element, so it is
  incident to nothing. A self-loop `(a, a)` gives a single incidence.
- **Padding elements** `inr (inr p)` are in no relation. They make the universe
  size match the declared size exactly. `Problem.size` charges `Nat.size a + Nat.size b`
  for the binary names of each edge's endpoints, and the encoding has one padding
  element per such unit. As a result, `Nat.card (Univ G) = Problem.size G` holds
  exactly (`Spec.card_univ`), so both size bounds of `Encoding` hold with constant
  `1` and exponent `1`.

  Padding is needed. Without it, a junk instance such as `⟨1, [(2^1000, 0)]⟩` would
  have declared size above 1000 on a universe of two elements, which breaks the
  `le_card` (no compression) bound. Endpoint values themselves are never written as
  numbers: an in-range endpoint *is* a node element, and an out-of-range one is not
  represented. No number needed capping.

`encoding.size` is `Problem.size` by definition (`encoding_size` is `rfl`).
The encoder `Spec.encRel` is a plain computable `def` that returns `Bool`.

## The problem on structures (`Spec.problem`)

For a structure `A`, let `Node A = {a // node a}`. Two nodes `u` and `v` are
**adjacent** (`NAdj`) when `u ≠ v` and some element `e` satisfies `edge e`,
`inc e u` and `inc e v`. `problem A` holds when the graph `(Node A, NAdj)` is
2-orientable (`TwoOrientable`). This means there is a relation `le` on `Node A`
with `IsLinearOrder`, such that every nonempty list of pairwise distinct nodes, in
which each consecutive pair `u, v` satisfies `NAdj u v ∧ le u v`, has length minus
one at most 2.

This follows `Problem.IsYes` closely: the same `IsLinearOrder` quantifier, the same
path notion (`≠ []`, `Nodup`, `IsChain` of "edge and `le`"), and the same length
bound. The only difference is that the node set is the set of `node`-marked elements.
Isomorphism invariance is `hasTwoOrientation_iso`. The problem does not require the
universe to be finite. As the library's README says, finiteness is a hypothesis of
the theorems.

Elements that are neither nodes nor edge elements, such as the padding, play no
role. Neither does an `inc` fact whose second argument is not a node.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a conjunction of three first-order sentences, written with the
library's `fo%` syntax:

1. `∀ x, ¬ (node(x) ∧ edge(x))`: no element is both a node and an edge element;
2. `∀ x y, inc(x, y) → edge(x) ∧ node(y)`: incidences go from edge elements to
   nodes;
3. `∀ x, edge(x) → ∃ y z, y ≠ z ∧ inc(x, y) ∧ inc(x, z) ∧ ∀ w, inc(x, w) → w = y ∨ w = z`:
   every edge element is incident to exactly two distinct nodes.

`realize_wfSentence` proves that the sentence means exactly the Lean predicate `WF`.
`wellFormed` is `DecisionProblem.ofSentence wfSentence`, as required.

The encoding of `G` satisfies `wfSentence` iff `G` is `Problem.WellFormed`, that is,
iff every listed edge joins two distinct nodes below `numNodes`. Clauses 1 and 2
hold for every encoded instance. Clause 3 fails exactly at the edge elements of
out-of-range or self-loop entries. The padding elements are allowed by the
sentence, since they are neither nodes nor edge elements. Up to isomorphism and the
number of such inert elements, the well-formed structures are therefore exactly the
encodings of well-formed instances.

## Faithfulness (`Spec.faithful`)

`encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)` is proved by cases:

- If `G` is not well-formed, `IsYes G` is false (it includes `WellFormed`), and the
  encoding fails clause 3 of `wfSentence` (`enc_not_wf`).
- If `G` is well-formed, the encoding satisfies `wfSentence` (`enc_wf`). The map
  `v ↦ inl v` is a bijection from `Fin numNodes` onto the nodes, and it carries
  `Problem.Adj G` to `NAdj` (`enc_adj`). 2-orientability transports along such
  bijections (`twoOrientable_congr`).

## The decoding (`Spec.decoding`)

The decoder `Spec.decode` is computable and always returns `some`. Given a presented
structure on `Fin card`:

- the nodes are the `node`-marked elements (`nodeSet`), numbered in increasing order
  by `Finset.orderEmbOfFin`, so `numNodes` is the number of marked elements;
- the edge list (`decEdges`) contains every pair `(a, b)` of node indices with
  `a ≠ b` such that some `edge`-element is `inc`-related to the `a`-th and `b`-th
  nodes. It is listed in both orientations.

The decoded instance is always `Problem.WellFormed`, and its adjacency is `NAdj`
read through the numbering. So `decode_sound` holds on every presented structure,
well-formed or not, and `decode_total` is trivial. Soundness is stated against
`problem` alone, as `Decoding` requires.

## Other choices

- The vocabulary is declared in `FirstOrder.Language` (as the library's catalog does),
  and `Spec.L` is an `abbrev` for it so that its `IsRelational` instance is found.
- `wfSentence` and `wellFormed` are `noncomputable`, as are the library's own
  sentences. Only the encoder (`encRel`, through `encoding.relBool`) and the decoder
  (`decode`, through `decoding.dec`) have to be computable, and they are.
