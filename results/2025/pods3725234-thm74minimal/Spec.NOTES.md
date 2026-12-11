# Notes on `Spec.lean`

`Spec.lean` restates `k-Minimal Sufficient Reason({0,1}, D_H)` (the problem
`Problem.IsYes q` of `Problem.lean`, with `k = q.val`) as a decision problem on finite
relational structures. It provides a faithful, size-honest encoding of the concrete
instances and a computable decoding of the well-formed structures. `MainStatement` says
that, for every odd `k ≥ 3`, the problem restricted to well-formed structures
(`wellFormed q ⊓ problem q`) is NP-hard in the library's sense (`NP.Hard`, hardness under
first-order reductions). `MainStatement` is stated, not proved. Everything else is proved,
using only the axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Vocabulary (`L q = Language.kmsr`, the same for every `k`)

| symbol | arity | meaning in an encoded instance |
|---|---|---|
| `dim c` | 1 | coordinate `c` is a dimension: `c < n`, where `n = x̄.length` |
| `xbit c` | 1 | `x̄[c] = 1` |
| `inX c` | 1 | `c` is (the capped value of) a component of `X` |
| `pos p` | 1 | point `p` is in `S⁺` |
| `neg p` | 1 | point `p` is in `S⁻` |
| `len p c` | 2 | `c < p.length` (the length of vector `p`, in unary) |
| `bit p c` | 2 | `p[c] = 1` |

`k` is the fixed parameter. It appears in the semantics, not in the structures.

## The encoding (`encoding q`, encoder `relBool`)

**Universe.** For an instance `I`, the universe is
`Univ I = Fin (bound I + 1) ⊕ {v // v ∈ S⁺ ∪ S⁻}`: the coordinates `0, …, bound I`, and then
one point per vector of the *set* `S⁺ ∪ S⁻`. Here

    bound I = max(|x̄|, max_{v ∈ S⁺∪S⁻} |v|, max_{i ∈ X} Nat.size i, |X|).

**Relations.** Their meanings are listed in the table above. Each relation holds only on the
sort shown: `dim`, `xbit`, `inX` on coordinates; `pos`, `neg` on points; `len`, `bit` on
(point, coordinate) pairs. Every relation is false on the other sorts.

**Choices.**

1. **Numbers in unary.** The dimension `n` is the size of the `dim`-marked set. The length of
   each vector `v` is the size of the set of coordinates `c` with `len v c`. The library's
   size bounds allow this, because each length is at most `bound I`, which is linear in the
   size of the instance.
2. **Components of `X` as coordinates, capped.** A component `i ∈ X` is written as the
   coordinate `min i (bound I)`. In a well-formed instance every `i ∈ X` is `< n ≤ bound I`,
   so the cap leaves it unchanged. An out-of-range component `i ≥ n` is sent to a coordinate
   `≥ n`, which is not a dimension. The structure then violates well-formedness
   (`inX → dim`), and the concrete instance is a no-instance, so the cap does not change the
   answer. The components cannot be written uncapped: `i` can be exponential in its
   binary-length cost `Nat.size i + 1`.
3. **Why `bound I` includes `max Nat.size i` and `|X|`.** `Problem.size` charges
   `Nat.size i + 1` for each `i ∈ X`, even when `i` is out of range. The capped encoding
   merges all out-of-range components into one coordinate. The no-compression bound
   (`le_card`) therefore needs enough coordinates to pay for them, and
   `Σ_{i∈X} (Nat.size i + 1) ≤ |X|·(bound I + 1) ≤ (bound I + 1)²` provides this. Likewise
   `|v| ≤ bound I` and `|x̄| ≤ bound I` bound the cost of the vectors, and each vector of any
   length (even a wrong one) can be laid out on the coordinates.
4. **Points are the set `S⁺ ∪ S⁻`.** A vector that lies in both `S⁺` and `S⁻` is a single
   element marked both `pos` and `neg`. This matches `Problem.classifiesPositive`: `T`
   ranges over subsets of the set `S⁺ ∪ S⁻`, and a point of `T` is positive iff it lies in
   `S⁺`.
5. **Size bounds.** The encoding has `Nat.card (Univ I) = bound I + 1 + |S⁺ ∪ S⁻|`, and
   - `card ≤ 2·size + 1` (`card_le`, linear), since `bound I ≤ size` and
     `|S⁺ ∪ S⁻| ≤ size`;
   - `size ≤ 4·(card + 1)²` (`le_card`).
   The declared size is exactly `Problem.size` (`encoding_size`, by `rfl`).
6. **Computability.** `relBool` is a plain `def`. It decides list lookups, `Finset`
   membership, and comparisons of natural numbers. The check script compiles it.

## The semantics on structures (`problem q`, predicate `Holds A k`)

These definitions follow `Problem.lean` literally. They are written once in a generic form
(`GCls`, `GSuff`, `GMin`, over a type of points, a type of vectors with a distance, and a
type of component sets). Both the structure semantics and the concrete one are instances of
this form.

- *Points*: the elements marked `pos` or `neg`. *Positive points*: the elements marked `pos`.
- *Vectors*: the predicates `z : A → Prop`. Only their values on the dimensions matter.
- *Distance* `dist z p`: the number of dimensions `c` with `z c ≠ bit p c` (Hamming distance
  over the dimensions).
- *Classification* `Classifies k z`: some set `T` of exactly `k` points has a strict
  majority (`k < 2·|T ∩ pos|`) of positive points, and every point of `T` is at least as
  close to `z` as every point outside `T`.
- *Sufficient reason* `Y ⊆ A`: every vector that agrees with `xbit` on the dimensions in `Y`
  is classified as `xbit` is.
- `Holds A k`: at least `k` points, the `inX`-marked set is a sufficient reason, and no
  strict subset of it is one.

The condition `|S⁺ ∪ S⁻| ≥ k` of `Problem.WellFormed` is part of `problem`, not of
`wellFormed`. Both conditions end up in `wellFormed q ⊓ problem q` either way. Placing it in
`problem` keeps `wfSentence` free of a `k`-dependent counting formula.

The semantics is invariant under isomorphism (`holds_iso`).

## Well-formedness (`wfSentence q`, `wellFormed q`)

`wfSentence` is a first-order sentence, the conjunction of:

1. `∃ c, dim(c)`: `n > 0`;
2. `∀ c, inX(c) → dim(c)`: `X ⊆ {0, …, n−1}`;
3. `∀ p c, (pos(p) ∨ neg(p)) → (len(p,c) ↔ dim(c))`: every vector of `S⁺ ∪ S⁻` has length `n`;
4. `∀ p p', point(p) → point(p') → (∀ c, dim(c) → (bit(p,c) ↔ bit(p',c))) → p = p'`:
   distinct points are distinct vectors, as `S⁺ ∪ S⁻` is a set.

The sentence does not require the elements to split into coordinates and points. Elements
that are neither (isolated junk) and elements that are both are allowed. The semantics and
the decoder handle them uniformly: dimensions are the `dim` elements, and points are the
`pos`/`neg` elements. On an encoded instance, conditions 1–3 hold exactly when the concrete
instance satisfies the corresponding conditions of `Problem.WellFormed`, and condition 4
then always holds (`enc_wf_iff`).

## Faithfulness (`faithful q`)

For every instance `I`, `Problem.IsYes q I ↔ wellFormed q (enc I) ∧ problem q (enc I)`.
This is proved for every instance, ill-formed ones included. An ill-formed instance has an
encoding that violates `wfSentence`, or that has fewer than `k` points.

## The decoding (`decoding q`, decoder `decode`)

On a presented structure `S` (universe `Fin S.card`), the decoder:

- lists the dimensions in increasing order (`dims`): dimension number `j` is component `j`;
- reads `x̄` and each point's vector off `xbit` and `bit` along that list;
- sets `S⁺` (resp. `S⁻`) to the image of the `pos` (resp. `neg`) elements, and `X` to the
  indices `j` of the `inX` dimensions;
- returns `none` unless three computable checks pass: some dimension exists; every `inX`
  element is a dimension; distinct points have distinct vectors.

The `len` relation is not read: on a decodable structure the decoded vectors all have length
`n` by construction. `sound`: the decoded instance is a yes-instance iff the structure
satisfies `problem q` (`decode_sound`). `total`: every structure satisfying `wfSentence`
passes the checks (`decode_total`). The decoder is a plain `def`, and the check script compiles it.
