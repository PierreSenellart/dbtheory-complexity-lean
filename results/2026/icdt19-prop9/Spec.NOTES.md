# Notes on Spec.lean (MinNodeMaxFlow, Proposition 9)

`Spec.lean` states Proposition 9 (“MinNodeMaxFlow is NP-complete”) for the decision
problem of `Problem.lean`, as

    def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is neither proved nor assumed. Everything else (`encoding_size`,
`faithful`, `decoding`) is proved, without `sorry` and using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). `scripts/check.sh` prints `CHECK PASSED`.

## Vocabulary `Spec.L`

Declared with the library's `fo_language` command (symbol prefix `mf`). Every symbol is
a relation:

| symbol | arity | meaning |
|---|---|---|
| `node` | 1 | the element is a vertex |
| `edge` | 1 | the element is an edge |
| `pos` | 1 | the element is a bit position (for writing capacities in binary) |
| `tail e v` | 2 | edge `e` leaves vertex `v` |
| `head e v` | 2 | edge `e` enters vertex `v` |
| `src` | 1 | the source |
| `snk` | 1 | the sink |
| `inf` | 1 | the edge has infinite capacity |
| `bit e p` | 2 | the binary digit of `e`'s capacity at position `p` is 1 |
| `le` | 2 | a linear order; among positions it gives the place values |
| `kappa` | 1 | a marked set whose cardinality is the bound κ |

Edges are elements of the universe, not pairs of vertices. This is what lets the
structure represent a *multigraph* with self-loops and with one capacity per edge, as
`Problem.Instance` allows (its `edges` is a list).

## The problem on structures (`Spec.problem`)

The semantics is written once, for an abstract network `Spec.Net A` (predicates `node`,
`edge`, `tail`, `head`, `src`, `snk`, `inf`, `kap`, and a capacity `cap : A → ℕ`). It
follows `Problem.lean` definition by definition:

- a flow is a function `F : A → ℝ`. Only its values on edges are ever read;
- `inflow F v` / `outflow F v` are `finsum`s of `F` over the edges whose head / tail is
  `v`;
- `IsFlow F`: `0 ≤ F e` on edges, `F e ≤ cap e` on edges not marked `inf`, and
  conservation at every vertex that is neither a source nor a sink;
- `value F`: the sum, over the source elements, of outflow minus inflow. When the
  structure is well formed there is exactly one source, so this is the net flow out of
  the source, as in `Problem.value`;
- `IsMaxFlow F`: a feasible flow with value at least that of every feasible flow. As in
  `Problem.lean`, if the value is unbounded there is no maximum flow, and the structure
  is a no-instance;
- `IsActive F v`: positive inflow and positive outflow;
- `Yes`: some maximum flow has `ncard {v | node v ∧ IsActive F v} ≤ ncard {x | kap x}`.
  This is “at most κ active nodes”, with κ the size of the marked set. As in
  `Problem.lean` (Problem.NOTES.md, item 7), the source and sink count as active if they
  have both positive inflow and positive outflow.

`Spec.netOf A` reads this network off an `L`-structure. The capacity of `e` is
`binNum le pos (bit e)` from the library (`DescriptiveComplexity.binNum`): the sum of
`2 ^ rank(p)` over the positions `p` with `bit e p`, where `rank(p)` is the number of
positions strictly below `p` in `le`. `Spec.Holds A := Finite A ∧ (netOf A).Yes`. The
`Finite` conjunct follows the library's convention for problems that compare
cardinalities. Isomorphism invariance comes from a general transport lemma
(`Net.Corr.yes_iff`) together with the library's `relMap_equiv₁/₂` and `binNum_equiv`.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a conjunction of first-order sentences, written with the library's
`fo%` syntax. `realize_wfSentence` proves that it expresses the readable predicate
`Spec.WF`:

1. `le` is a linear order (reflexive, transitive, antisymmetric, total) on the whole
   universe;
2. every element is exactly one of a vertex, an edge or a position;
3. `tail` and `head` relate edges to vertices only. Every edge has exactly one tail and
   exactly one head;
4. there is exactly one source and exactly one sink, both vertices, and they are
   different elements;
5. `inf` marks only edges, `bit` relates only edges to positions, and `kappa` marks only
   vertices.

These are the conditions that cut out the structures representing instances. Item 4
matches `Problem.WellFormed`'s `source ≠ sink`, and items 3–4 match its range
conditions. Items 1 and 5 hold of every encoded instance and remove junk (for example an
order that is not linear, which would make the place values meaningless). The
well-formedness predicate puts no constraint on the number of positions, and none on
`bit` for infinite edges, which are ignored.

## The encoding (`Spec.encoding`)

The universe of an instance `I` is `EncUniv I = Fin I.numNodes ⊕ Fin I.edges.length ⊕
Fin (Problem.size I)`:

- **Vertices**: one element per vertex `0, …, numNodes − 1`. So `numNodes` is written in
  unary, as the number of `node` elements. `Problem.size` also counts it in unary.
- **Edges**: one element per entry of the edge list, in list order. Entry `(u, w, c)` has
  `tail` to vertex `u` and `head` to vertex `w` when these are vertices. When `c = none`
  it is marked `inf`. When `c = some k` it has `bit` to exactly the positions `p` with
  `k.testBit p`.
- **Bit positions**: `Problem.size I` of them. This is enough for every capacity, since
  `Nat.size k ≤ bitLength k < Problem.size I`.
- **Order** `le`: compares `encRank`, i.e. all vertices by index, then all edges by list
  position, then all positions by index. Position `p` therefore has rank `p`, and the
  capacity read back is `k`.
- **Source and sink**: the vertex whose index equals `I.source` (resp. `I.sink`) is
  marked. These are not numbers in the structure but marked elements.
- **κ**: the vertices of index `< I.κ` are marked `kappa`, so exactly `min I.κ I.numNodes`
  elements are marked (`ncard_kappa`).

### Number representations

- **κ is capped, then written in unary.** The encoder replaces κ by
  `min κ numNodes ≤ Problem.size I`, and that number is the size of the marked set. The
  cap does not change the answer: active vertices are among the `numNodes` vertices, so
  “at most κ active vertices” and “at most `min κ numNodes` active vertices” are
  equivalent (field `kap` of `Spec.Matches`). Without the cap, a unary κ would break
  `card_le`, because `Problem.size` counts κ in binary.
- **Capacities are in binary.** `Problem.size` counts their bit length. A unary
  capacity (a marked set of `k` elements) would break `card_le`. Capping is not
  available either: replacing a capacity by its minimum with a polynomial bound changes
  maximum flows and hence the answer. So capacities are binary numbers over the
  position block, read by the library's `binNum`.
- **numNodes** is unary (the vertex elements), as in `Problem.size`.
- **Edge endpoints, source and sink** are not numbers in the structure. They are
  relations to, or marks on, vertex elements.

### Size bounds

`encoding.size = Problem.size` holds by `rfl` (`encoding_size`). The cardinality of the
universe is `numNodes + |edges| + size`. Both `numNodes ≤ size` and `|edges| ≤ size`
hold (every edge has `edgeSize ≥ 1`), so `card ≤ 3 (size + 1)` (`card_le`) and
`size ≤ card` (`le_card`). Both bounds are linear. The position block also accounts for
the bits of numbers that do not otherwise appear in the universe: binary source and
sink indices, and the uncapped κ.

### Non-well-formed concrete instances

`Problem.IsYes` includes `Problem.WellFormed`. The encoding of an instance that is not
well formed fails `wfSentence` (`wellFormed_of_enc_WF`):

- a source or sink index out of range marks no vertex;
- `source = sink` marks one vertex both `src` and `snk`;
- an edge endpoint out of range leaves that edge without a tail or head.

So `faithful` holds for every concrete instance, against `wellFormed ⊓ problem`.
Conversely, a well-formed instance encodes to a well-formed structure (`enc_WF`).

### Computability

The encoder `encRel` is a plain `def` built from `match`, `decide` on `ℕ`/`Fin`
equalities and comparisons, `Option.getD` and `Nat.testBit`. `scripts/CheckSpec.lean`
compiles it. It has also been run, together with the decoder, on small instances in a
scratch file outside the project. For `⟨3, [(0,1,some 5),(1,2,none),(0,2,some 2)], 0, 2, 7⟩`,
encoding then decoding gives the same instance with κ capped to 3. Instances with an
out-of-range endpoint, or with `source = sink`, decode to `none`.

## The decoding (`Spec.decoding`)

`Spec.decode S` first decides `WF (Fin S.card)`, which is decidable because the relations
of a `FinPresentation` are `Bool` tables. If `WF` fails it returns `none`. Otherwise it
returns `decInst S`:

- the vertices, listed in increasing order of `Fin S.card` (`nodesL`). Vertex number `k`
  is the `k`-th of them, and `numNodes` is their number;
- the edges, in increasing order (`edgesL`). Each becomes `(tail index, head index,
  capacity)`, where an index is `List.findIdx` of the unique tail/head among the
  vertices. The capacity is `none` for `inf` edges. Otherwise it is
  `∑ 2 ^ rankB p` over the positions `p` with `bit e p`, where `rankB p` counts the
  positions strictly below `p` (a `Finset` computation equal to `binNum`, lemma
  `binNum_eq_finsetSum`);
- the source and sink, as the indices of the unique `src`/`snk` vertex;
- `κ`, the number of `kappa` elements. No cap is needed here.

`decode_sound` and `faithful` both rest on one lemma, `Spec.Matches.isYes_iff`. If a
network matches a concrete instance along injections of its vertices and edges (same
tails, heads, source, sink and capacities, and a marked set that compares like κ with
every possible number of active vertices), then the instance is a yes-instance exactly
when the network is. Flows correspond through composition with the edge injection, and
`Function.extend` gives the converse direction. `decode_total` holds because a
`wellFormed` presentation satisfies `WF`.

## Other choices

- Flows are functions on the whole universe, and only their values on edges are used.
  This avoids subtypes in the semantics and keeps isomorphism transport simple.
- The order covers the whole universe, not just the positions. This is the same
  convention as the library's binary-weighted vocabulary (`Language.binWeights`). The
  order on vertices and edges plays no role in the semantics.
- Junk structures (outside `wellFormed`) still get a well-defined, isomorphism-invariant
  semantics, for example value summed over all sources and capacities on non-edges
  ignored. These conventions matter only off well-formed structures, and the statement
  only uses `wellFormed ⊓ problem`.
