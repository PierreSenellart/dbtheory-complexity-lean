# Notes on Spec.lean

`Spec.lean` states Theorem 3.2 (decision variant) of the paper on finite structures:

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

It gives the vocabulary `Spec.L`, the problem `Spec.problem`, the well-formedness sentence
`Spec.wfSentence` (and `Spec.wellFormed := DecisionProblem.ofSentence Spec.wfSentence`), the
encoding `Spec.encoding` of `Problem.Instance` (with `Spec.encoding_size`), its faithfulness
`Spec.faithful`, and the decoding `Spec.decoding`. `MainStatement` is neither proved nor assumed.
Everything else is proved, with no `sorry` and no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.

## Vocabulary `Spec.L`

It is relational, with the symbols given by the inductive `Spec.Rel`:

| symbol | arity | meaning |
| --- | --- | --- |
| `tup` | 1 | `tup t`: `t` is a *tuple element* (one per tuple of `S`) |
| `val i`, for `i : Fin 5` | 2 | `val i (t, v)`: the `i`-th component of the tuple element `t` is the *value element* `v` |
| `thr` | 1 | `thr x`: `x` is in the *marked set*, whose cardinality is the threshold |

The five component relations come from one constructor `Rel.val (i : Fin 5)`, so the
encoder, the sentence and the decoder handle all positions at once. The vocabulary is
declared by hand in the shape `fo_language` would give it: an inductive of symbols indexed by
arity, `Spec.L := ⟨fun _ => Empty, Rel⟩`, and an `IsRelational` instance. The abbreviations
`tupR`, `valR i`, `thrR` name the symbols.

## Semantics `Spec.problem`

For a structure `A`, `Spec.Holds A` says that there are finite sets `T` (exactly the elements
satisfying `tup`) and `M` (exactly the elements satisfying `thr`) such that `T` is non-empty
and `|M| ≤ weitzmanOn ham T`. Here:

- `Agree i t u` means that some element `v` satisfies `val i (t, v)` and `val i (u, v)`, so
  `t` and `u` share a value at position `i`;
- `ham t u` is the number of positions `i : Fin 5` with `¬ Agree i t u`. On well-formed
  structures this is the Hamming distance;
- `weitzmanOn d T` is the Weitzman diversity for an arbitrary distance `d`. It is defined by
  the same recursion as `Problem.weitzman` (Equation (1) of the paper): `0` on sets with at
  most one element, otherwise `max_{a ∈ T} (weitzmanOn d (T ∖ {a}) + d(a, T ∖ {a}))`, with
  `distTo d a T = min_{b ∈ T} d a b`. The lemma `weitzman_eq` shows that
  `Problem.weitzman S = weitzmanOn Problem.dist S`.

The semantics is defined for every structure, not only well-formed ones. If `A` is infinite,
the finite sets `T` and `M` may not exist, and then `A` is a no-instance. Isomorphism
invariance (`holds_of_equiv`) comes from the invariance of `weitzmanOn` under injective maps
that preserve the distance (`weitzmanOn_image`). The empty structure, and any structure with
no tuple element, is a no-instance, as is an instance with `S = ∅` in `Problem.IsYes`.

## Well-formedness `Spec.wfSentence`

It is a first-order sentence written with the library's `fo%` syntax, the conjunction of:

1. every tuple element has a value element at each position:
   `⋀ i, ∀ t, tup(t) → ∃ v, val i (t, v)`;
2. that value is unique: `⋀ i, ∀ t v w, val i (t, v) ∧ val i (t, w) → v = w`;
3. tuple elements form a set: two tuple elements that share the value at every position are
   equal.

The lemma `realize_wfSentence` states what the sentence means (`Spec.WF`). Well-formedness
deliberately allows anything that does not affect how the instance is read:

- elements outside every relation (the encoder's padding elements are of this kind);
- `val` facts whose first argument is not a tuple element (the semantics and the decoder
  only read `val i (t, ·)` for tuple elements `t`);
- marked elements of any kind, including tuple elements or value elements (only the size of
  the marked set counts);
- any number of marked elements, so the threshold is not required to be below the cap.

## Encoding `Spec.encoding`

### Universe

For an instance `I = (S, th)`, the universe `EncUniv I` is the disjoint sum of:

1. `{t // t ∈ S}`: one tuple element per tuple of `S`;
2. `{v // v ∈ vals I}`: one value element per data value occurring anywhere in `S`. The
   values are shared across positions, since the Hamming distance only compares the values
   at the same position;
3. `CompBits I = Σ (t, i), Fin (bitLength (t i))`: one padding element per bit of each
   component of each tuple;
4. `Fin (cap I)`: the marked elements, with `cap I = min th (5·|S|)`;
5. `Fin (bitLength th)`: one padding element per bit of the threshold.

The `DecidableEq` and `Fintype` instances of this five-fold sum are declared explicitly. With
the default `synthInstance.maxSize`, instance search does not find them.

### Relations (`encRel`, a computable `Bool`-valued function)

- `tup` holds exactly of the elements of block 1;
- `val i (t, v)` holds exactly when `t` is the tuple element of a tuple `t₀`, `v` is the value
  element of a value `n`, and `t₀ i = n`;
- `thr` holds exactly of the elements of block 4.

The padding elements (blocks 3 and 5) are in no relation.

### Data values: abstract elements, not binary numerals

In the paper, data values come from an abstract set `D`, and with the Hamming distance only
equality between components at the same position matters. So a data value is encoded as an
element, and two components are equal exactly when they point to the same value element. The
binary digits of the values are not encoded. Problem.lean writes data values in binary for
the size, and so the size bound `le_card` (size ≤ poly(|universe|)) requires the universe to
grow with the binary lengths of the values. That is the role of the padding block 3: it has
exactly `Σ_{t ∈ S} Σ_i bitLength (t i)` elements, the component part of `Problem.size`. These
elements carry no information.

### Threshold: capped, then unary

The threshold is written in unary, as the size of the marked set. The size of the threshold
in `Problem.size` is its binary length, so writing `th` itself in unary would violate the
size bound `card_le`. The encoder therefore caps it first: `cap I = min th (5·|S|)`.

- *The cap preserves the answer.* Every Hamming distance between 5-tuples is at most 5. So
  for non-empty `S`, `δ_W(S) ≤ 5(|S| − 1) < 5|S|` (`weitzmanOn_le`, `weitzman_lt`), and
  `min th (5|S|) ≤ δ_W(S) ↔ th ≤ δ_W(S)`. For `S = ∅` both sides are no-instances.
- *The cap is polynomial (linear) in the size.* Each tuple contributes at least 5 bits, so
  `5·|S| ≤ Problem.size I`.

Block 5 (`bitLength th` padding elements) supplies the binary length of the threshold for
`le_card`. Without it, an instance with a huge threshold would be encoded on a universe that
is too small for its size.

### Size bounds

`card_univ` computes
`|EncUniv I| = |S| + |vals I| + Σ_{t,i} bitLength (t i) + cap I + bitLength th`, while
`Problem.size I = Σ_{t,i} bitLength (t i) + bitLength th` (`size_eq`). Since
`5|S| ≤ Σ_{t,i} bitLength (t i)`, `|vals I| ≤ 5|S|` and `cap I ≤ 5|S|`:

- `card_le`: `|EncUniv I| ≤ 4 · (size + 1)`;
- `le_card`: `size ≤ |EncUniv I| + 1`.

`encoding.size` is `Problem.size` itself, so `encoding_size` holds by `rfl`.

### Faithfulness

`Spec.faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`. Every encoded
structure satisfies `wfSentence` (`enc_wf`), and `Holds (EncUniv I) ↔ Problem.IsYes I`
(`enc_holds`). On the tuple elements, `ham` is the Hamming distance of the underlying tuples
(`enc_ham`). The marked set has `cap I` elements.

## Decoding `Spec.decoding`

The decoder `Spec.decode : FinPresentation Spec.L → Option Problem.Instance` is a plain
computable definition:

- it first checks well-formedness on the relation tables (`WFCheck`, decidable by finite
  enumeration and equivalent to `WF` by `Iff.rfl`), and returns `none` if the check fails;
- otherwise it returns `decodeInstance`. Each tuple element `t` becomes the tuple
  `i ↦ compOf t i`, where `compOf t i` is the index in `Fin card` of the value element `v`
  with `val i (t, v)`, found with `List.find?` (so value elements are named by their
  positions in the presentation). `S` is the set of these tuples, and the threshold is the
  number of marked elements. The decoder does not cap the threshold, since capping is not
  needed for soundness.

Soundness (`decode_sound`): on a well-formed presentation, `compOf` is injective on the tuple
elements (condition 3) and turns `ham` into the Hamming distance (conditions 1 and 2), so
`Problem.IsYes (decodeInstance P) ↔ problem (Fin P.card)` (`decodeInstance_isYes`).
Totality (`decode_total`): a presentation that satisfies `wfSentence` passes `WFCheck`. The
decoded instance has data values and a threshold below the size of the presentation, so its
`Problem.size` is polynomial in it.

## Computability

`encRel` (hence `encoding.relBool`) and `decode` (hence `decoding.dec`) are computable;
`scripts/CheckSpec.lean` compiles both. `wfSentence`, `wellFormed`, `ham` and the proofs are
`noncomputable` or `Prop`-valued, which the interface allows.

## Sanity checks

Evaluation (in a scratch file, not part of the deliverable) confirmed the following:

- for `S = {(1,2,3,4,5), (1,2,3,4,6), (7,7,7,7,7)}` and `th = 8`, `δ_W(S) = 6`, the size is
  41, the universe has 59 elements, the cap is 8, and there are 3 tuple elements;
- the decoder reads back a hand-written well-formed presentation correctly;
- the decoder returns `none` on a presentation where a tuple element lacks values.
