# Notes on `Spec.lean`: RES_set(abcd|be|ef) on finite structures

`Spec.lean` states Proposition 7.8 of the published paper (Proposition 7.12 of
the full version), first language, as

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

It also gives the encoding of the concrete instances of `Problem.lean` and the
decoding of structures back into instances that tie this statement to
`Problem.IsYes`. This file describes every choice made.

## Vocabulary `Spec.L`

- One **binary** relation symbol `edge x` for each letter `x ∈ Σ = {a, b, c, d, e, f}`
  (`Rel.edge : Letter → Rel 2`). A fact `u --x--> v` of the database is the
  tuple `(u, v)` in the relation `edge x`. This is how the paper itself reads a
  graph database: "a relational database on an arity-two signature Σ"
  (Section 2).
- One **unary** relation symbol `marked` (`Rel.marked : Rel 1`). Its number of
  elements is the budget `k`. This is the library's unary representation of
  numbers, used by Vertex Cover, Set Cover, Graph Crawling and others.
- No function symbols, so `L.IsRelational` holds. The language is written by
  hand rather than with `fo_language`, so that the six letter relations are a
  single constructor indexed by `Problem.Letter`. The walk definitions then
  match those of `Problem.lean` letter for letter.
- `Spec.lean` adds a `Fintype Problem.Letter` instance (the six letters, listed
  in `allLetters`). The decoder needs it to enumerate the facts of a
  presentation. `Problem.lean` is unchanged.

## The problem `Spec.problem`

For an `L`-structure `A`:

- `Facts A` is the set of triples `(u, x, v)` with `edge x u v`.
- `Marked A` is the marked set.
- `WalkFrom F u w` and `Sat F` are `Problem.HasWalkFrom` and
  `Problem.Satisfies`, written for an arbitrary node type and a `Set` of facts.
  They use the same `Problem.lang`, so the language is the same list of three
  words.
- `ResYes A` holds when `A` is finite and some `C ⊆ Facts A` with
  `C.ncard ≤ (Marked A).ncard` leaves no `L`-walk in `Facts A \ C`.

This is `RES_set(Q_L, D) ≤ k` with `D = Facts A` and `k = |Marked A|`.
Finiteness is part of the yes-instances, as in the library's other threshold
problems: cardinality thresholds only make sense on finite structures.
Isomorphism invariance (`resYes_iso`) is proved by moving facts and marks along
the isomorphism.

Conventions on arbitrary structures (none of these need excluding):
- Elements in no fact are allowed and ignored, like nodes outside the active
  domain.
- Marked elements can be anywhere: only their number matters.
- A structure with more marked elements than facts is a yes-instance, just like
  a concrete instance with `k ≥ |D|`.

## Well-formedness: `wfSentence = ⊤`

Every finite `L`-structure is read as a concrete instance with the same answer:
its facts become the database, with nodes renamed to element indices, and the
number of its marked elements becomes `k`. No structure is junk, so the
well-formedness sentence is the true sentence `⊤`. `wellFormed` is
`DecisionProblem.ofSentence ⊤`, which every structure satisfies
(`wellFormed_holds`). So `wellFormed ⊓ problem` agrees with `problem` on every
structure.

## The encoding `Spec.encoding`

For an instance `I = (D, k)`:

- **Size.** `encoding.size = Problem.size`, so `encoding_size` holds by `rfl`.
- **Universe.** `Fin (Problem.size I)`: one element per unit of the textbook
  size.
  - The universe cannot be just the active domain (or the active domain plus
    the facts). `Problem.size` counts the binary lengths of the node names, so
    a single fact `2^1000 --a--> 0` has size about 1000 with only 2 nodes. The
    `le_card` bound (size polynomial in the number of elements) would then
    fail.
  - Taking exactly `size I` elements makes both bounds hold trivially:
    `card = size`.
  - The elements beyond the active domain are padding: they are in no fact
    (some of them may be marked, see below), and the semantics ignores them.
- **Nodes.** The active domain is `adom D`, the tails and heads of the facts.
  Node `u` is placed at its rank `rank D u = |{v ∈ adom D | v < u}|`. So the
  active domain occupies `0, …, |adom D| − 1` in increasing order of node
  names.
  - The rank is injective on the active domain.
  - It stays below `|adom D| ≤ 2|D| < size I`, since every fact contributes at
    least 3 to the size and `k` at least 1.
  - `place I` is the map into the universe used in the proofs. It is the rank,
    clamped to `size I − 1` so that it has the right type; the clamp is never
    active on the active domain.
- **Facts.** `edge x i j` holds iff some fact `u --x--> v` of `D` has
  `rank u = i` and `rank v = j`.
- **Budget (capped, then unary).**
  - `marked i` holds iff `i < min k |D|` (`cappedK I`): the marked set is the
    initial segment of length `min k |D|`.
  - Writing `k` itself in unary would break `card_le`, since `k` can be
    exponential in `bitLength k`.
  - Capping at `|D|` does not change the answer: every contingency set
    `D' ⊆ D` has `|D'| ≤ |D|`, so `|D'| ≤ k ⟺ |D'| ≤ min k |D|`
    (`isYes_iff_capped`).
  - `|D|` is polynomial (linear) in the size, and `min k |D| ≤ |D| < size I`,
    so the segment fits in the universe.
- **Computability.** The encoder `encRelBool` is a plain `def`: a `decide` over
  a bounded existential on the finite set `D`, and a comparison of naturals.
  `scripts/CheckSpec.lean` compiles it. The `#guard`s at the end of
  `Spec.lean` run it on a small instance.
- **Size bounds.** Both come from `Encoding.linear_bound` with constant 1,
  because the universe has exactly `size I` elements.

## Faithfulness `Spec.faithful`

`Problem.IsYes I ↔ (wellFormed ⊓ problem) (encoding.Univ I)`. The proof chains
the following steps:

- the concrete definition, read over the set of facts (`isYes_iff_set`);
- the cap on `k` (`isYes_iff_capped`);
- the description of the encoded facts as the image of `D` under the node
  placement (`facts_encoding`);
- the count of the marked set, `min k |D|` (`marked_encoding`);
- the transport of contingency sets and walks along a node renaming that is
  injective on the nodes of the facts (`res_image_iff`).

Walks transport along such a renaming because each of the three words of the
language is nonempty, so every node of a walk is incident to a fact.

## Decoding `Spec.decoding`

`decode S` reads a presentation `S` (on `Fin S.card`) as follows:

- the database is the set of `(i, x, j)` with `edge x i j` in `S`, with
  elements `i` read as the natural numbers `i.val`;
- the budget `k` is the number of marked elements.

It never returns `none`, which matches `wfSentence = ⊤`, so `total` holds by
`rfl`. `sound` uses the same transport lemma, with `Fin.val` as the node
renaming, plus the count of marked elements. The decoder is a plain `def`,
compiled by `scripts/CheckSpec.lean` and run by a `#guard` on a small
presentation.

## `MainStatement`

`MainStatement` is exactly the required definition. It is neither proved nor
assumed anywhere.
