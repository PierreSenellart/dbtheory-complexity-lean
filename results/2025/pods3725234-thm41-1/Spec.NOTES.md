# Notes on `Spec.lean`

`Spec.lean` states Theorem 4.1 (1) of the PODS 2025 paper (k-Minimum Sufficient
Reason(ℝ, D_p) is NP-hard for every fixed odd `k ≥ 1` and integer `p > 0`). It uses the
DescriptiveComplexity library and the concrete problem of `Problem.lean`:

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

Everything except `MainStatement` is proved: the size bounds, faithfulness, iso-invariance,
and the soundness and totality of the decoder. No `sorry` is used and no axiom is added.
`scripts/check.sh` prints `CHECK PASSED`.

## Dependence on the fixed part

The vocabulary `L q`, the well-formedness sentence `wfSentence q`, the encoding `encoding q`
and the decoder `decoding q` do not depend on `q`. Only the problem `problem q` uses `q.k`
and `q.p`. `L q` is an `abbrev` for the vocabulary `Spec.msr`.

## Vocabulary (`Spec.msr`, prefix `ms`)

| symbol | arity | meaning |
|---|---|---|
| `pos v` | 1 | `v` is a positive example (an element of `S⁺`) |
| `neg v` | 1 | `v` is a negative example (an element of `S⁻`) |
| `inp v` | 1 | `v` is the input vector `x̄` |
| `dim d` | 1 | `d` is a dimension (an index in `{1,…,n}`) |
| `posn t` | 1 | `t` is a bit position |
| `ell d` | 1 | `d` is marked; the number of marked elements is the bound `ℓ` |
| `le t t'` | 2 | the order of the bit positions (place values) |
| `has v d` | 2 | the vector `v` has a coordinate in dimension `d` |
| `minus v d` | 2 | the coordinate of `v` in dimension `d` is negative |
| `num v d t` | 3 | bit `t` of the numerator (absolute value) of that coordinate is 1 |
| `den v d t` | 3 | bit `t` of the denominator of that coordinate is 1 |

## The problem on structures (`Spec.Holds`, `Spec.problem`)

A structure `A` is read as follows.

* **Numbers.** `numVal v d` and `denVal v d` are the library's `binNum`: the sum of `2^rank`
  over the bit positions marked by `num v d ·` (resp. `den v d ·`), where the rank of a
  position is the number of positions strictly below it in `le`.
* **Coordinates.** The coordinate of `v` in `d` is the real number
  `coordVal v d = (±numVal v d) / denVal v d`, negative exactly when `minus v d`. This is
  ordinary real division, so a zero denominator would read as `0`. Well-formed structures
  have no zero denominators (see below).
* **Vectors.** The dimensions are the subtype `Dims A = {d // dim d}`. The real vector of an
  element `v` is `vecVal v : Dims A → ℝ`.

`Holds A k p` says three things:

1. `A` is finite.
2. There is an input vector `x₀` (`inp x₀`) such that every vector (`pos`, `neg` or `inp`)
   has a coordinate (`has`) in every dimension.
3. `gYes k p S⁺ S⁻ x̄ ℓ` holds, where `S⁺` is the *set of real vectors* of the `pos` elements,
   `S⁻` is the same for the `neg` elements, `x̄ = vecVal x₀`, and `ℓ` is the number of `ell`
   elements.

`gYes` restates `Problem.IsYes` on real vectors indexed by an arbitrary finite type of
dimensions:

* There is at least one dimension.
* `|S⁺ ∪ S⁻| ≥ k`.
* `ℓ > 0`.
* Some set `X` of dimensions with `|X| ≤ ℓ` is a sufficient reason.

The `k`-NN classifier keeps the paper's optimistic definition, exactly as in `Problem.lean`:
some `k`-subset `T` of `S⁺ ∪ S⁻` has a strict majority in `S⁺` and is at least as close as every
example outside `T`. The distance is `(∑ᵢ |yᵢ − zᵢ|^p)^(1/p)` (a `finsum` over the dimensions).
The quantifier over `ȳ` ranges over all real vectors.

Using sets of real vectors matches `Problem.lean`, which uses `pos.toFinset` and
`neg.toFinset`:

* Two elements with the same coordinates count as one example.
* A vector that is both positive and negative is counted in the majority as positive, as in
  the paper's definition.

Isomorphism invariance (`holds_of_iso`) holds for all structures, finite or not.

## The encoding (`Spec.enc`, `Spec.encoding`)

For an instance `I = (pos, neg, x, ℓ)` with `s = Problem.size I`, the universe is

```
EUniv I = (Fin |pos| ⊕ Fin |neg| ⊕ Unit) ⊕ Fin (dimCount I) ⊕ Fin s
```

It has one element per entry of `pos` and per entry of `neg`, one element for `x`,
`dimCount I` dimensions, and `s` bit positions.

* **Dimensions.** `dimCount I` is the largest length among `x` and all example vectors. The
  dimension count therefore does not presuppose that the lengths agree.
* **Coordinates.** For a vector `w` and a dimension `i < dimCount I`, the encoded coordinate is
  `c = (list of w).getD i 0`:
  * `minus` holds iff `c < 0`;
  * `num` carries the binary digits (`Nat.testBit`) of `|c.num|`;
  * `den` carries the binary digits of `c.den`;
  * `has w i` holds iff `i` is below the length of the list of `w`.

  The entries past the end of a shorter list are written as `0`, and `has` records that they
  are missing.
* **Positions.** Position `t` has place value `2^t`, and `le` is the order of `Fin s`. One
  position per unit of the declared size is enough, because each numerator and denominator
  has bit length at most `ratSize c ≤ s`.
* **Rationals.** A rational is written in binary as sign, numerator and denominator. The
  declared size counts its bit lengths, and numerators can be exponential in it. A unary
  encoding would violate the `card_le` bound (no padding).
* **The bound ℓ.** The declared size counts `ℓ` in binary (`ℓ.size`), so `ℓ` cannot be written
  in unary. The encoder therefore **caps** it: it marks with `ell` the first
  `min ℓ (dimCount I)` dimensions. The capped number is written in **unary**, as the size of
  the marked set.
  * Capping does not change the answer. On a well-formed instance `dimCount I = n`. Every
    `X ⊆ {1,…,n}` has `|X| ≤ n`, so `|X| ≤ ℓ ⟺ |X| ≤ min ℓ n`. Since `n > 0`,
    `ℓ > 0 ⟺ min ℓ n > 0`.
  * On an instance whose lengths disagree, both sides are no-instances.
* **Size bounds.**
  * `card = |pos| + |neg| + 1 + dimCount I + s ≤ 5·(s + 1)`. Each vector costs at least 1 in
    `size`, and each length is below the vector's size.
  * `s ≤ card`.

  Both bounds are linear. `encoding_size` holds by `rfl`.
* **Computability.** `encRel` is a plain `def` with `Bool` values. It is compiled by
  `scripts/CheckSpec.lean`.

Faithfulness (`Spec.faithful`) is proved for **every** concrete instance, including
instances that are not well formed in the sense of `Problem.WellFormed`:

* A dimension mismatch shows as a missing `has`, which makes `Holds` false.
* `n = 0`, `|S⁺ ∪ S⁻| < k` or `ℓ = 0` makes `gYes` false.
* Every encoded structure satisfies `wfSentence`.

## Well-formedness (`Spec.wfAll` = `Spec.wfSentence q`)

`wfAll` is a first-order sentence, the conjunction of five parts:

1. `wfInput`: there is exactly one input vector.
2. `wfOrder`: `le` is a linear order on the bit positions (reflexive, transitive,
   antisymmetric and total there).
3. `wfSorts`: every element has exactly one of the sorts positive example, negative example,
   input vector, dimension, bit position.
4. `wfTyping`: each relation only relates elements of the right sorts:
   * `ell` marks dimensions;
   * `le` relates positions;
   * `has` and `minus` relate a vector to a dimension;
   * `num` and `den` relate a vector, a dimension and a position.
5. `wfDen`: every coordinate of every vector in every dimension has a nonzero denominator,
   that is, some bit position carries a bit `1` of it.

Choices about what is *not* required:

* Fractions need not be in lowest terms. That is not first-order; a structure denotes the
  rational `±N/D` whatever `N` and `D` are.
* A negative sign with numerator `0` denotes `0`.
* Missing coordinates (`has` false) are allowed in well-formed structures, as encodings of
  instances whose vectors have different lengths. `Holds` makes them no-instances.
* Duplicate vectors are allowed, like duplicate list entries.
* The number of bit positions is free.

## The decoder (`Spec.Dec.dec`, `Spec.decoding`)

`dec` is a plain computable `def` on `FinPresentation`s. It is compiled by
`scripts/CheckSpec.lean`, and it was run on small presentations: an encoded instance decodes
back to itself, with `ℓ` capped.

1. It lists the `inp` elements. If there is not exactly one, it returns `none`. This is the
   only junk case, and it is excluded by `wfInput`.
2. If some vector lacks a coordinate in some dimension, it returns the fixed no-instance
   `⟨[], [], [], 0⟩`, whose input vector is empty.
3. Otherwise it orders the dimensions as in `Fin S.card` and reads each vector as the list of
   its coordinates in that order. Each coordinate is the rational
   `(±natB num) / (natB den)`, with `natB` the `Finset` sum of `2^rank`. The decoder returns:
   * the `pos` elements as `pos`;
   * the `neg` elements as `neg`;
   * the input vector as `x`;
   * the number of `ell` elements as `ℓ`.

`sound` holds for every presentation the decoder accepts, well formed or not. `total` holds
for every structure satisfying `wfSentence`.
