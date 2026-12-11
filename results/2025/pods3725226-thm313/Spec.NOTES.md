# Notes on `Spec.lean`: D-3GMOP on finite structures (Theorem 3.13)

`Spec.lean` states the hardness half of Theorem 3.13: the decision problem D-3GMOP
(Definition 3.12) is NP-hard. It does this with the library's notions:

```
def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
```

`MainStatement` is neither proved nor assumed. Everything else is proved and uses only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Declarations

| Lean | Role |
|---|---|
| `Spec.L` | The vocabulary (relational, declared with the library's `fo_language`). |
| `Spec.problem` | D-3GMOP on structures. Its predicate is `Spec.Holds`. |
| `Spec.wfSentence`, `Spec.wellFormed` | The well-formedness sentence and `DecisionProblem.ofSentence wfSentence`. |
| `Spec.encoding`, `Spec.encoding_size` | The encoding of `Problem.Instance`, and the proof that its size is `Problem.size`. |
| `Spec.faithful` | `encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`. |
| `Spec.decoding` | A computable `Decoding L wellFormed Problem.IsYes problem`. |
| `MainStatement` | The claim: `NP.Hard (wellFormed ⊓ problem)`. |

## The vocabulary

Every element of a structure has one of three sorts, each marked by a unary relation:

* `v1`: a node of `V₁(G)`;
* `v2`: a node of `V₂(G)`;
* `pos`: a bit position.

The other relations are:

* `le p q` (binary): the order of the bit positions, which fixes their place values;
* `edge a b` (binary): `{a, b}` is an edge, with `a ∈ V₁(G)` and `b ∈ V₂(G)`;
* `wbit a b p` (ternary): the numerator of the weight of the edge `{a, b}` has bit 1 at
  position `p`;
* `den p`, `qnum p`, `qden p` (unary): the bits of the common denominator `d`, of the
  numerator of `q`, and of the denominator of `q`.

A set `b` of positions denotes the number `binNum le pos b = ∑_{p ∈ b} 2^rank(p)`. Here
`rank(p)` is the number of positions `q ≠ p` with `le q p`. This is the library's
`DescriptiveComplexity.binNum`, the same reading used by the binary-weighted problems of the
catalog (Knapsack and its relatives).

Edges are a binary relation between nodes, not separate elements. Each weight is attached to
its edge through the ternary `wbit`. The bipartition is part of the structure, through `v1`
and `v2`, just as it is part of the input in the paper and in `Problem.lean`.

## Numbers: binary, not unary

The instance contains these numbers: the common denominator `den`, one weight numerator per
edge, and the numerator `qNum` and denominator `qDen` of the threshold. `Problem.size` counts
each of them by its binary length, following Section 3.3 of the paper, which represents
numbers in binary.

Writing any of them in unary, as the size of a marked set, would need a universe as large as
the number. That is exponential in `Problem.size`, so it would violate `card_le`. Capping
does not help either. The answer depends on exact comparisons of rationals: is
`qNum / qDen ≤ (∑ a_e) / (den · |F|)` for sets `F` of edges? Replacing any of these numbers by
its minimum with a polynomial bound changes such comparisons in general, for example the
weight `a / den` when `den` is large. So no number of the instance is written in unary or
capped. All of them are written in binary on the bit positions.

The node counts `n₁` and `n₂` are not numbers in this sense. The nodes are universe elements,
so the representation is already unary, and `Problem.size` also counts nodes in unary.

## The encoding (`Spec.encoding`)

For an instance `I`, the universe `Spec.Univ I` is

```
(Fin I.n₁ ⊕ Fin I.n₂) ⊕ Fin (Problem.size I)
```

It holds the `n₁` nodes of `V₁(G)`, the `n₂` nodes of `V₂(G)`, and `size I` bit positions.
The encoder `Spec.relBool` is a plain computable `def`:

* `v1`, `v2` and `pos` mark the three summands.
* `le` is the order of the positions by index, and relates nothing else. The position of
  index `p` therefore has rank `p` and place value `2^p`.
* `edge (inl (inl i)) (inl (inr j))` holds exactly when some entry of `I.edges` has the form
  `(i, j, _)` (`Spec.hasEdge`).
* `wbit (inl (inl i)) (inl (inr j)) (inr p)` holds when `(i, j)` is an edge and bit `p` of
  `numAt I i j` is 1. Here `numAt I i j` is the numerator of the *first* entry for `(i, j)`.
  This is the same entry that `Problem.weight` reads, through `List.find?` with the same
  predicate.
* `qnum` and `qden` write the bits of `qNum` and `qDen`.
* `den` writes the bits of `den`, with one exception, the **listing convention**. If the
  listing of `I` is incorrect (`Spec.listingOK I = false`), the encoder writes no bits of
  `den`, so the structure's denominator is `0`. A listing is incorrect when some entry refers
  to a node `i ≥ n₁` or `j ≥ n₂`, or when some pair `(i, j)` is listed twice. Such an
  instance is a no-instance of `Problem.IsYes` (first two conjuncts of `IsValidInput`). Its
  encoding is then a no-instance of `problem`, because `problem` requires a positive
  denominator. These two listing defects are the only ones a structure cannot show directly:
  in a structure, an edge is a pair of existing nodes and a pair is an edge at most once. The
  check is a syntactic test on the list. Every other validity condition is read off the
  structure by `problem` itself.

**Positions: `size I` of them.** Every number of `I` has binary length at most `size I`, so
it fits on the positions. This choice also makes both size bounds of `Encoding` immediate:

* `card_le`: `card = n₁ + n₂ + size I ≤ 2 · (size I + 1)`, since `n₁ + n₂ ≤ size I`.
* `le_card`: `size I ≤ card`.

Taking only as many positions as the longest number needs would break `le_card`. The list
`edges` may repeat a pair any number of times, so it can make `size I` arbitrarily large
compared to the number of nodes and bits. In the encoding, the repeated pairs collapse into
one `edge` fact.

`Spec.encoding_size : encoding.size = Problem.size` holds by `rfl`.

## The problem on structures (`Spec.problem`, `Spec.Holds`)

`Spec.Holds A` says that `A` is finite (`∃ _ : Fintype A`) and that the following data form a
yes-instance of D-3GMOP:

* `V₁ = {a // v1 a}` and `V₂ = {a // v2 a}`;
* the edge set `{(a, b) | edge a b}`;
* the weight `wnum a b / denom A`, where `wnum a b = binNum le pos (wbit a b)` and
  `denom A = binNum le pos den`;
* the threshold `qnum A / qden A`.

"Yes-instance" is defined by `Spec.gYes`, which restates the definitions of `Problem.lean` for
arbitrary finite node types `V₁` and `V₂` instead of `Fin n₁` and `Fin n₂`:

| `Spec` | `Problem` |
|---|---|
| `gInduced` | `inducedEdges` (Def. 3.1) |
| `gAvg` | `avgWeight` (Def. 3.2) |
| `gBlock` | `IsCompleteBlock` (condition (1) of Def. 3.3) |
| `gInSol` | `InSol` (Def. 3.3, with condition (2) written out literally, not via Thm. 3.7) |
| `gValid` | the conditions of `IsValidInput` other than the listing conditions |
| `gYes` | `IsYes` |

On `Fin n₁` and `Fin n₂` these definitions *are* those of `Problem.lean`, up to the listing
conditions. `Spec.isYes_iff` states this:

```
Problem.IsYes I ↔ listingOK I ∧ gYes (edgeSet I) (numAt I) I.den I.qNum I.qDen
```

The problem reads these definitions on the structure. Partitions are Mathlib
`Finpartition`s of the node set, as in `Problem.lean`, and weights are compared exactly in
`ℚ`. The validity conditions of `IsValidInput` are part of `problem`, just as they are part
of `IsYes`:

* positive denominator;
* `0 < weight numerator ≤ denominator` on every edge;
* no isolated node;
* degree at most 3;
* `qNum > 0` and `qDen > 0`.

Data that violate them make a no-instance. The weight bits of a pair that is not an edge are
never read.

Isomorphism invariance holds because `gYes` is invariant under relabeling nodes along
bijections (`Spec.gYes_iff_of_equiv`). The numbers transport along isomorphisms
(`binNum_equiv`).

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence, the conjunction of these conditions:

* `wfSorts`: every element is exactly one of `v1`, `v2`, `pos`.
* `wfEdges`: `edge a b` implies `v1 a` and `v2 b`.
* `wfWbits`: `wbit a b p` implies `edge a b` and `pos p`.
* `wfBits`: the elements marked `den`, `qnum` or `qden` are positions.
* `wfOrder`: `le` relates positions only, and is a linear order on them (reflexive,
  transitive, antisymmetric, total).

These are the conditions for a structure to *represent* an instance in the format of the
encoding. `Spec.realize_wfSentence` states the meaning of the sentence as a proposition,
`Spec.WF`. Every encoded instance satisfies it (`Spec.wf_enc`). This includes the instances
with an incorrect listing, so `wellFormed` excludes no encoding.

The validity conditions of D-3GMOP are deliberately left out of `wellFormed` and kept in
`problem`:

* degrees, isolated nodes, the weight range and `q > 0` are properties of the input;
* the paper's D-3GMOP and `Problem.IsYes` treat a violation as a no-instance, not as an
  ill-formed one.

So `wellFormed ⊓ problem` has the same yes-instances as `problem` among the structures that
represent instances. A violation of validity makes a no-instance there, as in `Problem.lean`.

## Faithfulness (`Spec.faithful`)

`faithful` states that for every instance `I`:

```
IsYes I ↔ wellFormed (enc I) ∧ problem (enc I)
```

`wellFormed (enc I)` always holds. `Spec.holds_enc_iff` proves `problem (enc I) ↔ IsYes I`:

* If the listing is correct, the nodes of the encoding are relabeled to `Fin n₁` and
  `Fin n₂`. Under this relabeling the edges match `Problem.edgeSet`, the weight numerators
  match `numAt`, and the numbers match `den`, `qNum` and `qDen`. The numbers are read back
  from their `Nat.testBit` digits with the library's `BinEnum`.
* If the listing is incorrect, both sides are false: the encoded denominator is 0.

## The decoding (`Spec.decoding`)

The decoder `Spec.decode` is a plain computable function. It returns
`some (decodeInst S)` for **every** presented structure `S`, so `total` holds trivially:
the decoder does not depend on well-formedness. The decoded instance is built as follows:

* `n₁` and `n₂` are the numbers of elements marked `v1` and `v2`, each numbered in increasing
  order (`dV1`, `dV2`).
* `edges` has one entry `(k, l, a)` for every pair with `edge (dV1[k]) (dV2[l])`. The weight
  numerator `a` is read off `wbit` at that pair, so the listing is correct by construction.
* `den`, `qNum` and `qDen` are read off `den`, `qnum` and `qden`.

Every number is read as `∑ 2^rank` with the rank computed by counting (`dNum`, `dRank`),
which equals `binNum` (`Spec.dNum_eq`).

Soundness (`Spec.decode_sound`) states `IsYes (decodeInst S) ↔ problem S`. It goes through
the same relabeling lemma as faithfulness. It holds on all structures, because the decoder
and `Holds` read a structure in the same way:

* an element marked both `v1` and `v2` counts on both sides in each;
* unmarked elements are ignored by both;
* numbers are read by `binNum` even when `le` is not a linear order.

## Executable checks

The `#guard`s at the end of `Spec.lean` run the encoder on a small instance (one edge of
weight `1/2`, threshold `1/2`). They also run the decoder on a hand-written presentation of
the same instance, which decodes to `(1, 1, [(0, 0, 1)], 2, 1, 2)`.
