# Notes on `Spec.lean`

`Spec.lean` uses the DescriptiveComplexity library to state Lemma 6.1, first sentence, of Im,
Moseley, Ngo, Pruhs ("checking if δ̂ ∉ Δ(DC) is NP-complete"), for the concrete problem
`Problem.IsYes` of `Problem.lean`:

    def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is neither proved nor assumed. Everything else is proved without `sorry`, using
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). That covers
`encoding_size`, the two size bounds of `encoding`, `faithful`, the isomorphism invariance of
`problem`, and the soundness and totality of `decoding`.

## Vocabulary `Spec.L`

`Spec.L` is declared with the library's `fo_language` command, with prefix `dc`. The predicates
`DCSlot`, `DCInN`, … read the symbols on a structure.

| symbol | arity | meaning |
| --- | --- | --- |
| `slot s` | 1 | `s` is an index of the lists `DC` and `δ̂` |
| `hasC s` | 1 | `DC` has an entry at index `s` |
| `hasD s` | 1 | `δ̂` has an entry at index `s` |
| `var v` | 1 | `v` is a variable |
| `inN v` | 1 | the variable `v` belongs to `[n]` |
| `pos p` | 1 | `p` is a bit position |
| `le a b` | 2 | a linear order of the universe; on the positions it gives the place values |
| `inX s v` | 2 | `v ∈ X` for the constraint at index `s` |
| `inY s v` | 2 | `v ∈ Y` for the constraint at index `s` |
| `num s p` | 2 | bit `p` of the numerator of the entry at index `s`, over the common denominator |
| `den p` | 1 | bit `p` of the common denominator of the entries of `δ̂` |

## The problem on structures `Spec.problem`

- `value b = binNum DCLe DCPos b` is the library's reading of a binary number from a set of
  positions: the sum of `2 ^ rank p`, where `rank p` counts the positions strictly below `p`.
  `numValue s` and `denValue A` are instances of it.
- `Cut W s` says that the set `W` of elements cuts the constraint at `s`: every `v` with
  `inX s v` is in `W` (that is, `X ⊆ W`), and some `v` with `inY s v` is not (`Y ⊈ W`).
- `cutSum A W` is the sum, in `ℕ`, of `numValue s` over the slots `s` cut by `W`. It is a
  `finsum` over the slots.
- `NotInDelta A` holds when some `W` contained in the `inN`-variables, and missing at least one
  of them (so `W ⊊ [n]`), has `cutSum A W < denValue A`.

Each entry of `δ̂` is `numValue s / denValue A`. So `cutSum A W < denValue A` says that the
entries over the constraints cut by `W` sum to less than `1`, i.e. `W` violates the constraint
of the LP for `Δ(DC)`. The nonnegativity part of `Δ(DC)` always holds, because the entries are
quotients of naturals. Thus `NotInDelta` is `δ̂ ∉ Δ(DC)`, with the variables of `[n]` being the
`inN`-elements.

Isomorphism invariance (`notInDelta_iso`) transports `W` along the isomorphism, the relations
with `relMap_equiv₁/₂`, the binary values with `binNum_equiv`, and the sum with
`finsum_mem_eq_of_bijOn`.

## Well-formedness `Spec.wfSentence`

`wfSentence` is a single first-order sentence, written with the library's `fo%` syntax. It is
the conjunction of the 19 clauses of the Lean proposition `WF`, in the same order, and
`realize_wfSentence` proves the two equivalent. The clauses say:

1. every element is exactly one of a slot, a variable, or a bit position;
2. `le` is a linear order of the whole universe (reflexive, transitive, antisymmetric, total);
3. typing:
   - `hasC` and `hasD` hold of slots only, and `inN` of variables only;
   - `inX` and `inY` relate a slot to a variable;
   - `num` relates a slot to a position, and `den` holds of positions only;
4. every slot has both `hasC` and `hasD`, i.e. `|δ̂| = |DC|`;
5. `inX s v → inY s v`, i.e. `X ⊆ Y`;
6. `inY s v → inN v`, i.e. `Y ⊆ [n]`;
7. some position has `den`, i.e. the common denominator is nonzero.

Clauses 4–7 are the conditions of `Problem.WellFormed`, read on the structure. An ill-formed
concrete instance is encoded into a structure that violates one of them, so it is a no-instance
of `wellFormed ⊓ problem`, as it is of `Problem.IsYes`. `Enc.wf_iff` proves that the encoding of
`I` satisfies `WF` exactly when `Problem.WellFormed I` holds.

Clauses 1–3 are typing conditions, and every encoded structure satisfies them. The sentence does
not require every variable to occur in a constraint or to be in `[n]`. Variables outside `[n]`
occur in no constraint of a well-formed structure (clauses 5 and 6), and `problem` ignores them.

## The encoding `Spec.encoding`

For an instance `I`, the universe is

    EncUniv I = Fin (numSlots I) ⊕ ({x // x ∈ varSet I} ⊕ Fin (numPos I))

It has three sorts.

**Slots.** There are `numSlots I = max |I.dc| |I.delta|` slots. Slot `s` carries:
- the constraint `I.dc[s]` if `s < |I.dc|` (then `hasC s`), through `inX` and `inY`;
- the entry `I.delta[s]` if `s < |I.delta|` (then `hasD s`).

Having one slot per index, rather than separate elements for constraints and entries, is how
the pairing of `DC` with `δ̂` by position is represented. An instance whose two lists have
different lengths still has an encoding. Some slot of it then lacks `hasC` or `hasD`, which
violates clause 4.

**Variables.** Variables are elements of the structure, and `[n]` is the marked set `inN`: a
unary representation of `n`, as the size of a marked set. The variables with an element are
`varSet I = range (varCap I) ∪ mentioned I`, where:
- `mentioned I` is the set of all variables occurring in some `X_i` or `Y_i`;
- `varCap I = min n (size I + 1)` is `n` capped at `size I + 1`.

The element of the variable `x` is marked `inN` when `x < n`. The numeric values of the
variables are not written in the structure; they appear only in the order `le`, which has no
meaning for variables.

- *Why no binary values.* The answer depends on a variable only through its identity and
  through whether it is in `[n]`. Renaming the variables injectively, with `[n]` renamed along,
  preserves `Δ(DC)` and the answer.
- *Why the cap.* `Problem.size` writes `n` in binary, so a set of `n` elements can be
  exponential in the size (for example `n = 2^k` with the single constraint `(∅, {0})`), and
  `card_le` would fail. The cap does not change the answer, for a well-formed `I`:
  - If `n ≤ size I + 1`, the `inN`-elements are exactly the variables `0, …, n-1`. The
    structure has the same `[n]` as `I`.
  - If `n > size I + 1`, then `|mentioned I| ≤ size I` (each mentioned variable contributes at
    least `2` to `finsetSize`). So some variable `x < size I + 1 < n` occurs in no constraint.
    The concrete instance is then a yes-instance: `V = [n] ∖ {x}` contains every `Y_i`, cuts no
    constraint, and its sum is `0 < 1`. The structure is a yes-instance for the same reason,
    because `x` has an `inN`-element.
  
  This is the case analysis `hR` of the bridge lemma below.
- *Ill-formed instances.* Variables `x ≥ n` occurring in a constraint (with `Y_i ⊄ [n]`) also
  get an element. It is not marked `inN`, so `inY s v → inN v` (clause 6) fails, as
  `Problem.WellFormed` does.

**Bit positions, and `δ̂` over a common denominator.** There are `numPos I = 2 · size I + 1` bit
positions. The entries of `δ̂` are written as integers over one common denominator:
- `commonDen I` is the product of all denominators `den_i`;
- the entry `(num_i, den_i)` is written as the numerator `scaledNum I (num_i, den_i) =
  num_i · (commonDen I / den_i)`, at slot `i`;
- `commonDen I` is written once, on `den`.

Every `den_i` divides `commonDen I`, so each entry `num_i / den_i` is represented exactly, as
`scaledNum / commonDen`: the structure carries the same vector `δ̂`. A zero denominator makes
the product zero, so no position has `den`, which violates clause 7, as `Problem.WellFormed`
requires.

**Size of the numbers.** No number of `δ̂` can be written in unary or capped:
- A unary numerator or denominator could be exponential in `size`.
- Capping changes the answer. For example, with `n = 1`, the constraint `(∅, {0})` and
  `δ̂ = ((2^k − 1)/2^k)`, the instance is a yes-instance. Capping both numbers at any bound
  below `2^k` makes the entry `1` and the instance a no-instance.

So the numbers are written in binary, as in the library's binary-weighted vocabulary
(`DescriptiveComplexity.Numbers.BinRel`, read by `binNum`). The common denominator has bit
length at most `Σ_i bitLength den_i + 1 ≤ size I + 1` (`commonDen_lt`). Each scaled numerator
is at most `num_i · commonDen I`, below `2^(2·size I + 1)` (`scaledNum_lt`). So all numbers fit
in `numPos I` positions.

**The order `le`.** It is the order of the key
- `s` for slot `s`;
- `numSlots I + p` for position `p`;
- `numSlots I + numPos I + x` for the variable `x`.

That is, first the slots, then the positions by index, then the variables. Position `p` has
rank `p`, hence place value `2^p` (`Enc.binEnum`, with the library's `BinEnum`). Ordering the
whole universe, not only the positions, follows the library's binary-weighted vocabulary
`binWeights`, whose `le` is also a linear order of the universe. `le` carries no information
about the instance other than the place values.

**The relations** are computed by the plain function `encRel`, with `Nat.testBit` for the bits
and `decide` for set membership and index bounds. The encoder is computable, which
`scripts/CheckSpec.lean` checks.

**Size bounds.** `encoding.size = Problem.size` holds by `rfl` (`encoding_size`). The bounds
are:
- `numSlots I ≤ size I` (each constraint and each entry of `δ̂` contributes at least `1`);
- `|varSet I| ≤ (size I + 1) + size I`;
- `numPos I = 2 · size I + 1`.

So the universe has at most `5 · (size I + 1)` elements (`card_le`), and at least `size I`,
counting the positions alone (`le_card`). Both bounds are linear.

## Faithfulness

`notInDelta_iff_isYes` (the bridge lemma) compares a well-formed instance `J` with a structure
`A`. It assumes:
- the slots of `A` are indexed injectively by the positions of `J.dc`;
- a map `g` sends the `inN`-elements injectively into `range J.n` and reaches every variable of
  every `Y_j`;
- `inX` and `inY` read through `g` give `X_j` and `Y_j`;
- the entries of `δ̂` are `numValue / denValue`, with `denValue > 0`;
- either `g` reaches all of `range J.n`, or both sides have a variable of `[n]` outside every
  `Y_j`.

It concludes `Problem.IsYes J ↔ NotInDelta A`.

`Enc.isYes_iff` applies it to the encoded structure, with `g` the value of a variable element,
when `Problem.WellFormed I` holds. Otherwise both sides are false, by `Enc.wf_iff`. `faithful`
is `Enc.isYes_iff`.

## The decoding `Spec.decoding`

`Dec.decode` is a plain computable function on `FinPresentation Spec.L`. It first checks,
computably (`checkB`):
- `inX s v → inY s v` for all `s` and `v`;
- `inY s v → inN v` for all `s` and `v`;
- the common denominator, read with `numB`, is nonzero.

If the check fails, it returns `none`. Otherwise it returns the instance with:
- `n` the number of `inN`-elements;
- variables numbered by `gB`: the `inN`-elements get `0, …, n-1` in increasing order, and any
  other element `a` gets `n + a`;
- `dc` and `delta` read off the slots, listed in increasing order. The constraint of slot `s`
  is the pair of images under `gB` of `{v | inX s v}` and `{v | inY s v}`. Its entry is
  `(numB (num s), numB den)`.

`numB` is the computable `Finset` sum equal to `binNum` (`Dec.numB_eq`).

Soundness (`Dec.decode_sound`) holds whenever the check passes, whatever the rest of the
structure: the decoded instance is well-formed, and the bridge lemma applies with `g = gB`.
Totality (`Dec.decode_isSome`) holds because clauses 5–7 of a well-formed structure make the
check pass. The decoder ignores `hasC` and `hasD`, the sorts, and whether `le` is a linear
order; soundness does not depend on them, since `problem` reads the numbers with the same
`binNum` that `numB` computes.

The encoder and decoder were run, outside the deliverables, on small instances:
- A well-formed instance decodes to the same constraints, with `δ̂` over the common denominator
  (`(1/2, 1/3, 1/1)` becomes `(3/6, 2/6, 6/6)`).
- An instance with `n = 5000` and the single variable `1000` decodes to `n = 33` and the
  variable `32`.
- An instance with `Y ⊄ [n]` decodes to `none`.

## Summary of choices

- Variables are elements of the structure, and `[n]` is the marked set `inN` (unary). `n` is
  capped at `size I + 1` before being written; this does not change the answer.
- The numeric values of the variables are not represented. Only identity and membership in
  `[n]` are, which determine the answer.
- `δ̂` is written over the common denominator `Π den_i`, in binary. Each scaled numerator is at
  slot `i`, and the denominator is written once. The vector `δ̂` is represented exactly.
- There is one slot per list index, so lists of different lengths can be encoded. Such
  structures violate `wfSentence`.
- `le` is a linear order of the whole universe, as in the library's `binWeights`. On positions
  it gives the place values.
- The conditions of `Problem.WellFormed` are in `wfSentence` (clauses 4–7), together with the
  typing conditions. `problem` is exactly `δ̂ ∉ Δ(DC)`.
