# Notes on `Spec.lean`

`Spec.lean` states Proposition 4.1 of the paper ("`RES_set(aa)` is NP-hard")
over finite structures, using the DescriptiveComplexity library:

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is neither proved nor assumed. Everything else (faithfulness,
the size bounds of the encoding, the soundness and totality of the decoding,
the meaning of the well-formedness sentence) is proved, with no `sorry` and
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
`scripts/check.sh` prints `CHECK PASSED`.

## Vocabulary `Spec.L`

Declared with the library's `fo_language`; symbol abbreviations are prefixed
by `rs` and the predicates that read them off a structure by `RS`.

| symbol | arity | meaning in an encoded instance |
|---|---|---|
| `node` | 1 | the element is a node of the database (active domain) |
| `pos` | 1 | the element is a bit position of node identifiers |
| `tok` | 1 | the element is a token; the number of tokens is the bound |
| `edge` | 2 | `edge(u, v)` iff the fact `u -a-> v` is in `D` |
| `bit` | 2 | `bit(u, p)` iff bit number `p` of the identifier of `u` is `1` |
| `lt` | 2 | the order of bit positions (`p` less significant than `q`) |

Since `Σ = {a}` (see `Problem.NOTES.md`), every fact has label `a`, so a set
database is the same as a binary relation on nodes. It is represented directly
by `edge`; the label is not stored.

## The problem `Spec.problem`

`HasSmallCut A` holds when `A` is finite and
`CutWithin RSEdge {x | RSTok x}.ncard` holds. Here `CutWithin E k` means there
is a finite set `C` of `E`-pairs with `|C| ≤ k` such that every two consecutive
pairs `x → y → z` of `E` have `(x, y) ∈ C` or `(y, z) ∈ C`. In other words,
removing `C` from `E` leaves no walk of length 2. Walks of length 2 are exactly
the `aa`-walks, and a self-loop `x → x` counts as one (take `x = y = z`). This
is `RES_set(Q_aa, D) ≤ k` with `k` the number of tokens. The problem ignores
the sorts, the bits and the order. Isomorphism invariance is proved
(`hasSmallCut_iso`).

`Finite A` is included, as in the library's tutorials, so that `ncard` is used
only on finite structures.

## The encoding `Spec.encoding`

For an instance `I = (D, k)`, the universe `Univ I` is the sum type

    {x : ℕ // x ∈ adom I} ⊕ (Fin (width I) ⊕ Fin (budget I))

* **Nodes.** `adom I` is the set of node identifiers occurring in a fact of `D`
  (the active domain, as in the paper, where nodes exist only through facts).
  `edge` holds between `inl u` and `inl v` iff `(u, a, v) ∈ D`.
* **Node identifiers in binary.** `width I` is the largest `Nat.size` of a
  node, i.e., the largest binary length of an identifier. There is one
  position element per bit position `0, …, width I − 1`, and `lt` is the usual
  order on them. `bit(inl u, p)` is `Nat.testBit u p`. Identifiers are names,
  and the problem ignores them. They are still represented, because
  `Problem.size` counts their binary lengths and the library's `le_card` bound
  requires that the universe be polynomially related to the declared size: an
  instance with a few facts on huge identifiers must not encode to a
  constant-size structure. Unary identifiers are ruled out by `card_le`, since
  an identifier `2^N` has size `N + 1`. Capping identifiers would change the
  answer by merging nodes. Binary is therefore the only option allowed by the
  bounds.
* **The bound `k`, capped, in unary.** The number of tokens is
  `budget I = min k (size I)`: `k` is replaced by its minimum with the size of
  the instance and then written in unary as the cardinality of the token sort,
  as the task asks. The cap is needed because `card_le` forbids writing an
  uncapped `k` in unary, as `Problem.size` counts `k` in binary. The cap does
  not change the answer, because the resilience is at most `|D| ≤ size I`
  (removing all facts leaves no walk). This is proved as `isYes_iff_cap`.
  The cap is `size I` rather than `|D|`: with `min k |D|`, an instance with
  few facts and a huge `k` would have a universe much smaller than its
  declared size (`Nat.size k`), which violates `le_card`. With
  `min k (size I)`, either `k ≤ size I` and there are `k ≥ Nat.size k`
  tokens, or there are `size I` tokens.
* **Size bounds.** `encoding.size` is `Problem.size` (`encoding_size` holds by
  `rfl`). The universe has `|adom| + width + budget` elements.
  - `card_le` (linear, `c = 4`): `|adom| ≤ 2|D| ≤ 2·size`,
    `width ≤ size` and `budget ≤ size`.
  - `le_card` (`c = 4`, `d = 3`): `size ≤ |D|·(1 + 2·width) + Nat.size k + 1`,
    with `|D| ≤ |adom|²`, and `Nat.size k` is covered by the tokens as
    explained above.
* **Computability.** `relBool` is `encRel`, a plain `def` built by pattern
  matching on the sum type, with `Finset` membership decided by `decide` and
  bits computed by `Nat.testBit`. The `#guard`s at the end of the file run it
  on a small instance.

## Well-formedness `Spec.wfSentence`

A single first-order sentence (written with the library's `fo%` syntax) that
conjoins the following conditions. `realize_wfSentence` proves that it is
equivalent to the Lean predicate `Spec.WF`.

1. every element has exactly one of the sorts `node`, `pos`, `tok`;
2. `edge` relates nodes only;
3. `bit` relates a node to a position only;
4. `lt` relates positions only;
5. `lt` is irreflexive,
6. transitive,
7. and total on positions (a strict linear order);
8. two distinct nodes differ on some bit position (identifiers are distinct);
9. for every position `p`, some node has a `1` bit at a position not below
   `p`: the most significant position is used, so the number of positions is
   exactly the largest binary length of an identifier (no leading positions);
10. every node occurs in some `edge` pair (nodes form the active domain).

Every encoded structure satisfies these conditions (`wf_enc`). Conversely,
up to isomorphism, a structure satisfying them is the encoding of the
instance read off its edges, its bits (ordered by `lt`) and its token count,
with one exception. The number of tokens of an encoding is
`min k (size I) ≤ size I`, and this inequality between cardinalities is not
first-order. A well-formed structure with more tokens than the size of the
instance it describes is therefore not literally an encoding, but it is
decoded (see below) to the instance with that many tokens as `k`, which has
the same answer. Every condition except the token count is captured exactly.

`wellFormed` is `DecisionProblem.ofSentence wfSentence`. It is
`noncomputable` only because the library's sentence combinators are. Neither
it nor `wfSentence` is part of the computable encoder or decoder.

## Faithfulness `Spec.faithful`

`encoding.Faithful IsYes (wellFormed ⊓ problem)`: for every instance `I`,
`IsYes I` holds iff the encoding of `I` is well-formed and `problem` holds on
it. Well-formedness is `wf_enc`. The equivalence with the problem chains:

* `isYes_iff_cutWithin`: `RES_set(Q_aa, D) ≤ k` iff `CutWithin` on the fact
  relation of `D` with bound `k`. A cut `D' ⊆ D` corresponds to its set of
  node pairs; the label is unique.
* `isYes_iff_cap`: the same with the bound `min k (size I)`.
* `cut_enc`: `CutWithin` transports from `ℕ` to the node subtype and then into
  the sum type, along injections whose ranges contain every edge
  (`cutWithin_map`).
* `tok_ncard`: the token sort has `budget I` elements.

## Decoding `Spec.decoding`

`decode S` reads a presented structure `S : FinPresentation Spec.L` and always
returns `some (D, k)` with

* `D = {(i, a, j) | edge(i, j)}`, where each element is named by its index in
  `Fin S.card`, and
* `k` = the number of `tok` elements.

The decoder therefore ignores the sorts, the bit vectors and the order.
Identifiers are names that the problem never looks at, and naming nodes by
index avoids decoding binary numbers. `decode_sound` proves that
`IsYes (decode S) ↔ problem (Fin S.card)` for every presentation, well-formed
or not, so the decoder never needs to return `none` and totality holds by
`rfl`. The `#guard` at the end of the file runs the decoder on a small
presentation.

## Other choices

* The structure is not given a separate element per fact. In set semantics
  with a single label, a fact is exactly an ordered pair of nodes, so a binary
  relation is exact and needs no well-formedness condition against duplicate
  facts.
* `CutWithin` requires `C` to be finite, so that it is meaningful on any type.
  It is stated generically, and used both on `ℕ`, for the concrete side, and
  on structures.
