# Notes on `Spec.lean`

`Spec.lean` states Proposition 4.12 of the paper ("`RES_set(axb|cxd)` is
NP-hard"; Proposition 4.13 in the full version) as
`MainStatement := NP.Hard (Spec.wellFormed ⊓ Spec.problem)`, over finite
structures of a relational vocabulary, together with a faithful, size-honest
encoding of the concrete instances of `Problem.lean` and a computable decoding
back to them. `MainStatement` is stated, not proved. Everything else is proved
without `sorry` and uses only the standard axioms.

## Vocabulary (`Spec.L = FirstOrder.Language.resGraph`)

| Symbol | Arity | Meaning |
|---|---|---|
| `edgeA`, `edgeX`, `edgeB`, `edgeC`, `edgeD` | 2 | `u --ℓ--> v` is a fact, for `ℓ` one of `a, x, b, c, d` |
| `marked` | 1 | the element belongs to the marked set; the number of marked elements is the threshold `k` |

A graph database in set semantics is a set of triples `(u, ℓ, v)` over the
fixed five-letter alphabet. That is exactly one binary relation per letter, so
the facts are the tuples of the edge relations and no separate "fact" elements
are needed. Set semantics comes for free: a relation holds or does not, so a
fact cannot be duplicated. `Spec.edgeRel : Problem.Letter → L.Relations 2`
links each letter to its symbol.

## Semantics (`Spec.problem`)

The semantics is written over an arbitrary node type `V`, so that the
concrete problem (nodes `ℕ`) and structures (nodes are elements) share it:

* `Edge V = V × Letter × V`, so `Problem.Fact` is `Edge ℕ`;
* `IsWalkIn S w`: every edge of the list `w` is in `S`, and the head of each
  edge is the tail of the next. This is `Problem.IsWalk` with `S` in place of
  the database;
* `HasLWalk S`: some walk in `S` has its label in `Problem.L = {axb, cxd}`.
  The language is reused from `Problem.lean`, not re-encoded;
* `ResLe S m`: some `C ⊆ S` with `C.encard ≤ m` has no `L`-walk left in
  `S \ C`.

On a structure `A`, `facts A` is the set of `(u, ℓ, v)` such that
`edgeRel ℓ (u, v)` holds, `marks A` is the set of marked elements, and
`problem` holds when `ResLe (facts A) (marks A).encard`. So the structure is a
yes-instance when some set of facts, no larger than the marked set, is a
contingency set. Cardinalities are `Set.encard`, so the predicate also makes
sense on infinite structures, as `DecisionProblem` requires. It is proved
isomorphism-invariant (`holds_of_equiv`). As in the paper, the walk notion is
the general one: a walk is a list of edges, and nodes and labels may repeat.

## Well-formedness (`wfSentence = ⊤`)

Every finite structure of `Spec.L` already represents an instance: its
elements are nodes, its edge tuples are the facts of a database, and its
number of marked elements is a natural number `k`. Elements in no edge are
nodes outside the active domain and do not affect the answer. Marked elements
may also carry edges, because the threshold only counts them. Nothing needs to
be excluded, so the well-formedness sentence is `⊤` and
`wellFormed ⊓ problem` holds on the same structures as `problem`. The decoder
below shows this concretely: it is total and sound on every presented
structure. The library's binary-weight decoder (`bwDecoding`) uses `⊤` in the
same way.

## Encoding (`Spec.encoding`)

For an instance `I = (D, k)`:

* **Universe**: `{v : ℕ // v ∈ adom I} ⊕ Fin (Problem.size I)`. These are the
  nodes of the active domain (tails and heads of facts of `D`), followed by
  `Problem.size I` padding cells.
* **Edges**: `edgeℓ (inl u) (inl v)` holds iff `(u, ℓ, v) ∈ D`. Padding cells
  carry no edges.
* **Threshold**: `marked` holds of the padding cells `inr j` with
  `j < min k |D|` (`Spec.cappedK`), and of no node. The number of marked
  elements is `min k |D|`.

Choices:

* **Threshold in unary, capped.** The threshold is written in unary as the
  size of a marked set, as asked. `Problem.size` counts `k` in binary
  (`bitLength k`), so writing `k` itself in unary would break `card_le`: one
  fact with `k = 2^n` has size `Θ(n)`. The encoder therefore first replaces
  `k` by `min k |D|`. This does not change the answer, because a contingency
  set is a subset of `D` and so has at most `|D|` facts (`Spec.resLe_min`;
  the faithfulness proof covers this step). Since `|D| ≤ Problem.size I`, the
  capped number fits in the padding.
* **Padding of `Problem.size I` cells.** `Problem.size` counts node
  identifiers in binary. A database whose few nodes have huge identifiers has
  a large size but a small active domain. Without extra elements, `le_card`
  (no compression) would fail. Node identifiers do not affect the answer (only
  equality between them matters), so the encoding keeps the nodes as they are
  and adds one isolated cell per unit of the textbook size. The marked cells
  are taken among these. The padding is linear, so `card_le` still holds.
* **Size bounds**: `|adom I| ≤ 2|D| ≤ 2 · size I`, because every fact
  contributes at least 3 to `size`. So `card = |adom I| + size I ≤ 3 · size I`
  (`card_le`, linear), and `size I ≤ card` (`le_card`, linear).
  `encoding.size = Problem.size` holds by `rfl` (`encoding_size`).
* **Computability**: `Spec.relBool` (via `edgeBool` and `markBool`) is a plain
  `def`, deciding `Finset` membership and a comparison. A computable
  `Fintype Problem.Letter` instance is declared in `Spec.lean`, since
  `Problem.lean` only derives `DecidableEq` and `Repr`.

## Faithfulness (`Spec.faithful`)

`Problem.IsYes I ↔ (wellFormed ⊓ problem) (encoding.Univ I)` for every `I`.
The proof has three parts:

* `isYes_iff`: `Problem.IsYes I ↔ ResLe ↑I.db I.k`, which converts between a
  `Finset` contingency set and a `Set`;
* `resLe_transfer`: `ResLe` is invariant under a node renaming that is
  injective on the nodes in use and maps the edge set onto the other one.
  Here the renaming sends a node to its number;
* `resLe_min`, together with `(marks …).encard = min k |D|`.

Well-formedness is `⊤`, so `Encoding.Faithful.inf` adds it.

## Decoding (`Spec.decoding`)

A presentation `S` (universe `Fin n`, `Bool` relation tables) decodes to the
following instance:

* `db = {(i, ℓ, j) | edgeℓ(i, j)}` with nodes the numbers `i, j < n`;
* `k = |{j | marked j}|`.

The decoder always returns `some`, so `total` is immediate. `sound` is the
same transfer lemma, applied to the injective renaming `Fin.val`. The decoder
is a plain computable `def`. It was run on a small presentation, and the
encoder on a small instance, to check that both evaluate.

## Statement

`MainStatement := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)`
is exactly the required form: every problem in the library's `NP` reduces, by
a first-order reduction, to `Res_set(axb|cxd)` on (well-formed) structures.
