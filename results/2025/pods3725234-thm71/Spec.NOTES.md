# Notes on Spec.lean

Statement, with the DescriptiveComplexity library, of Theorem 7.1 of the
published paper (Theorem 6 in the full version): `k-Counterfactual
Explanation({0, 1}, D_H)` is NP-complete for every fixed odd `k ≥ 1`. The
fixed part `q : Problem.Param` is the odd integer `k = q.1`.

`MainStatement` is `∀ q, NP.Complete (Spec.wellFormed q ⊓ Spec.problem q)`.
It is stated and neither proved nor assumed. Everything else (`encoding_size`,
`faithful`, `decoding`) is proved, with the standard axioms only.

## Vocabulary (`Spec.L q`)

`L q` is the relational vocabulary `Language.counterfactual` (declared with the
library's `fo_language`) for every `q`. The vocabulary does not depend on `k`.
`k` enters only through `Spec.problem q`. The symbols are:

| symbol | arity | meaning on an encoded instance |
| --- | --- | --- |
| `plus v` | 1 | the vector element `v` belongs to `S⁺` |
| `minus v` | 1 | the vector element `v` belongs to `S⁻` |
| `pos p` | 1 | `p` is a coordinate element |
| `one v p` | 2 | vector `v` has bit `1` at coordinate `p` |
| `coord v p` | 2 | coordinate `p` is below the length of `v` |
| `xone p` | 1 | `x̄` has bit `1` at coordinate `p` |
| `xcoord p` | 1 | coordinate `p` is below the length of `x̄` |
| `ell p` | 1 | `p` is in the marked set carrying the distance bound |

## The encoding (`Spec.encoding q`)

For an instance `I = (S⁺, S⁻, x̄, ellNum, ellDen)`, the universe `Spec.Univ I`
is the disjoint sum of three parts:

1. **Vector elements**: one element per vector of `S⁺ ∪ S⁻`, i.e. the subtype
   `{v // v ∈ S⁺ ∪ S⁻}`. A vector in both `S⁺` and `S⁻` is a *single* element
   carrying both `plus` and `minus`. This matches `Problem.lean`, where `S⁺` and
   `S⁻` may intersect and such a vector counts once in `T` and as a member of
   `S⁺` in the majority test.
2. **Coordinate elements**: `Fin N`, where `N = dim I` is the largest length of a
   vector of the instance, `x̄` included. When the instance is well formed,
   `N = n = |x̄|`.
3. **Padding elements**: `Fin ((Nat.size ellNum + 1) + (Nat.size ellDen + 1))`.
   They carry no relation (see "Numbers" below for why they exist).

The relations (`Spec.relBool`, which dispatches to `plusB`, `minusB`, `posB`,
`oneB`, `coordB`, `xoneB`, `xcoordB`, `ellB`) are:

- `plus`, `minus`: membership of a vector element in `S⁺`, resp. `S⁻`.
- `pos`: the coordinate elements.
- `one(v, p)`: `v[p] = 1`, read as `false` beyond the length of `v`.
- `coord(v, p)`: `p < |v|`. `xone(p)`: `x̄[p] = 1`. `xcoord(p)`: `p < |x̄|`.
- `ell(p)`: `p < ⌊ellNum / ellDen⌋`, using natural-number division.

`x̄` has no element of its own. Its bits are the unary relation `xone` on the
coordinates. If `x̄` also happens to be a training vector, nothing changes.

All relations are computed by plain `def`s (`Finset` membership on `List Bool`,
`List.getD`, comparisons). `scripts/CheckSpec.lean` compiles them. On a small
instance the encoder was evaluated with `#eval`, and the decoder, applied to a
hand-written presentation of the same instance, returned exactly that instance.

### Numbers: cap, then unary

`ℓ = ellNum / ellDen` is a rational whose numerator and denominator are counted
in binary in `Problem.size`. A unary encoding of `ellNum` or `ellDen` would
break the `card_le` bound. So the encoder caps the number before writing it in
unary:

- A Hamming distance `d` is a natural number with `d ≤ n`. When `ellDen > 0`,
  `d · ellDen ≤ ellNum` iff `d ≤ ⌊ellNum / ellDen⌋` (`Nat.le_div_iff_mul_le`),
  iff `d ≤ min(⌊ellNum / ellDen⌋, n)`.
- The encoded number is therefore `min(⌊ellNum / ellDen⌋, N)`, and `N` is
  polynomial in the size. It is written in unary as the set of coordinates
  `p < ⌊ellNum / ellDen⌋`, which has exactly that cardinality. The cap is built
  in: there are only `N` coordinates to mark.
- Degenerate bounds give the answer "no" in both worlds. If `ellDen = 0`, then
  `⌊ellNum / 0⌋ = 0` in Lean, and `ell` is empty. If `ellNum < ellDen`
  (in particular if `ellNum = 0`), then `⌊ℓ⌋ = 0`. With a bound of 0, the only
  candidate is `ȳ = x̄`, which is never a counterfactual. So the abstract problem
  says "no", as `Problem.IsYes` does: through `WellFormed` when `ellDen = 0` or
  `ellNum = 0`, and because no `ȳ` exists when `0 < ellNum < ellDen`.

**Padding.** The size counts `Nat.size ellNum + Nat.size ellDen`, which can be
much larger than everything else. The capped unary bound does not account for
it, so without extra elements `le_card` would fail (for example, with
`ellNum = 2^m`). The padding elements, one per bit of `ellNum` and `ellDen` plus
one each, keep the universe as large as the declared size. They are
unconstrained and play no role in `Spec.problem`.

### Size bounds

- `card_le`: `|Univ I| = |S⁺ ∪ S⁻| + N + pad ≤ 3 · (size I + 1)`.
- `le_card`: `size I ≤ 3 · (|Univ I| + 1)²`. Each vector costs at most `N + 1`,
  and there are at most `|S⁺ ∪ S⁻|` vectors in each of `S⁺` and `S⁻`.
- `encoding_size` holds by `rfl`: the declared size is `Problem.size`.

## Well-formedness (`Spec.wfSentence q`, `Spec.wellFormed q`)

`wfSentence` is a first-order sentence (written with the library's `fo%`).
`realize_wfSentence` shows it is equivalent to `Spec.Rels.WF`, the conjunction
of:

1. coordinates are not vector elements (`pos → ¬plus ∧ ¬minus`);
2. `one` relates vector elements (`plus ∨ minus`) to coordinates;
3. `coord(v, p) ↔ (plus v ∨ minus v) ∧ pos p`: every vector has exactly the
   coordinates as positions, so all vectors have the same length `n`;
4. `xone` marks coordinates;
5. `xcoord p ↔ pos p`: `x̄` has length `n`;
6. `ell` marks coordinates;
7. distinct vector elements differ at some coordinate (`S⁺` and `S⁻` are sets,
   with no repeated vector).

Choices:

- `coord` and `xcoord` exist only so that an instance whose vectors do not all
  have length `|x̄|` (which `Problem.WellFormed` rejects) is encoded as a
  structure that is not well formed. Conditions 3 and 5 fail on it, because
  some coordinate `< N` lies beyond the length of a shorter vector or of `x̄`.
  On well-formed structures both relations are full.
- The other conditions of `Problem.WellFormed` are **not** in the sentence:
  `n > 0`, `|S⁺ ∪ S⁻| ≥ k`, `ellDen > 0` and `ellNum > 0`. Each of them already
  forces the answer "no" in the semantics of `Spec.problem`:
  - if `n = 0`, the only `ȳ` is `x̄` itself;
  - if `|S⁺ ∪ S⁻| < k`, the classifier is constantly `0`;
  - for the bound, see "Numbers" above.

  So the sentence only describes the shape of the encoding. The lemma
  `Spec.isYes_iff` shows that, when the lengths match, `Problem.IsYes` is
  exactly the existence of a counterfactual within `⌊ellNum / ellDen⌋`.
- Well-formed structures may have any number of padding elements (elements that
  are neither vectors nor coordinates) and any subset of coordinates marked
  `ell`. Only the cardinality of the `ell` set matters.
- The sentence does not depend on `k`.

## The problem (`Spec.problem q`)

`Spec.problem q` holds on `A` when `(relsOf A).Yes q.1` holds. That is, `A` is
finite, and there is a predicate `y` on `A` (a vector, given as the set of
coordinates where it has bit `1`) such that both of the following hold:

- `Classif k xone` and `Classif k y` differ;
- the number of coordinates where `xone` and `y` differ is at most the number of
  coordinates marked `ell`.

Here `Classif k z` is the optimistic `k`-NN classifier, transcribed from
`Problem.classifiesPositive`:

- some set `T` of vector elements has `|T| = k` and
  `k < 2 · |{t ∈ T | plus t}|`;
- for every `t ∈ T` and every vector element `u ∉ T`,
  `dist z t ≤ dist z u`.

`dist z t` is the number of coordinates `p` where `one(t, p)` and `z p` differ.

- All counts are `Set.ncard`, and only coordinate elements are counted, so the
  semantics ignores junk outside the coordinates.
- `ȳ` ranges over all subsets of coordinates, which is all of `{0,1}^n`, as in
  `Problem.IsYes` (item 7 of Problem.NOTES.md).
- `Finite A` is part of the predicate, as in the library's examples:
  cardinality thresholds are only meaningful on finite structures.
- Isomorphism invariance is proved by transporting all eight relations along the
  isomorphism (`Rels.Corr`).

## Faithfulness (`Spec.faithful q`)

`IsYes q I ↔ wellFormed (enc I) ∧ problem (enc I)` for every instance `I`.

- If some vector of `S⁺ ∪ S⁻` does not have length `|x̄|`, both sides are false
  (`not_wf_encRels`).
- Otherwise the encoded structure is well formed (`wf_encRels`). Listing its
  coordinates as `0, …, n-1`, the general bridge `Spec.yes_iff_lists` turns the
  abstract problem back into the concrete question, with bound
  `min(⌊ellNum / ellDen⌋, n)`. `Spec.isYes_iff` and `hamming ≤ n` close the
  argument.

## Decoding (`Spec.decoding q`)

The decoder `Spec.decode` takes a `FinPresentation`:

- It first runs `wfB`, a Boolean computation of `Rels.WF`, and returns `none`
  if `wfB` fails.
- Otherwise it returns `decodeInst S`:
  - the coordinates are listed in increasing order of `Fin S.card`;
  - each vector element becomes the list of its `one`-bits at the coordinates
    (`readVec`);
  - `S⁺` and `S⁻` are the images of the `plus`- and `minus`-elements;
  - `x̄` is read off `xone`;
  - `ℓ = c / 1`, where `c` is the number of coordinates marked `ell`;
  - padding elements are dropped.

Soundness uses the same bridge `Spec.yes_iff_lists`, with the decoder's
enumeration of the coordinates. Totality holds because a well-formed
presentation passes `wfB` (`wfB_iff`).
