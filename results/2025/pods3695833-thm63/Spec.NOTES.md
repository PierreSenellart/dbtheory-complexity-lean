# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.3 of Arenas, Merkl, Pichler, Riveros (decision variant of
`DiversityImplicit[δ_sum-min]`) with the DescriptiveComplexity library, for the problems of
`Problem.lean`. Its declarations:

| Lean | Role |
|---|---|
| `Spec.Rel`, `Spec.Lang`, `Spec.L q` | the vocabulary (the same for every `q`) |
| `Spec.Le`, `Spec.Pos`, `Spec.Bit`, `Spec.KBit`, `Spec.NumBit`, `Spec.Neg`, `Spec.DenBit` | the relations read off a structure |
| `Spec.wordLen`, `Spec.letter`, `Spec.word`, `Spec.num`, `Spec.inst` | the instance `(I, k, thNum, thDen)` read off a structure |
| `Spec.problem q` | the problem on structures |
| `Spec.wfSentence q`, `Spec.wellFormed q` | well-formedness |
| `Spec.relB`, `Spec.encoding q`, `Spec.encoding_size q` | the encoder |
| `Spec.faithful q` | faithfulness of the encoding for `wellFormed q ⊓ problem q` |
| `Spec.decode`, `Spec.decoding q` | the decoder |
| `MainStatement` | `∃ q, NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)` |

## The vocabulary

The vocabulary has one binary relation and six unary ones:

- `le a b`: a linear order on the universe.
- `pos a`: `a` carries a letter of the word `I`.
- `bit a`: the letter carried by `a` is `true` (`1`).
- `kBit a`, `numBit a`, `denBit a`: the binary digit of `k`, of `|thNum|`, or of `thDen` at
  the place value `2 ^ rank(a)` is `1`. Here `rank(a)` is the number of elements strictly
  below `a` in `le`.
- `neg a`: the numerator `thNum` is negative.

The language `Spec.Lang` does not depend on the fixed part. `Spec.L q` is `Spec.Lang` for
every `q` (an `abbrev`). The fixed part `(ℐ, ⟦·⟧, u)` is not represented in the structures.
It is part of the problem `problem q`, exactly as `Problem.IsYes q` is parameterised by `q`.

## Reading an instance off a structure (`Spec.inst`)

For any structure `A` (finite or not; only finite ones matter):

- **The word `I`** (`Spec.word`) has length `wordLen A`, the number of `pos`-elements. Its
  `i`-th letter (`Spec.letter A i`) is `true` iff the `pos`-element of rank `i` among the
  `pos`-elements is marked `bit`. The rank is the library's `bitRank le pos`, the number of
  `pos`-elements strictly below. So `I` is the sequence of `bit` values along `le` on the
  `pos`-elements. `bit` on non-`pos` elements is ignored.
- **The numbers** `k`, `|thNum|` and `thDen` (`Spec.num A b`) are the library's binary
  decoding `binNum le (fun _ => True) b`. Every element of the universe is a bit position,
  with place value `2 ^ rank`, and `b` marks the digits equal to `1`. This is the
  representation of `DescriptiveComplexity.Numbers.BinRel`, used by the catalog's Knapsack,
  but with all elements as positions.
- **The sign** of `thNum` is negative iff some element is marked `neg`. Then
  `thNum = -|thNum|`; otherwise `thNum = |thNum|`.

## The problem (`Spec.problem q`)

`problem q` holds of `A` iff `le` is a linear order (`IsLinOrd`, the library's notion) and
`Problem.IsYes q (inst A)`. All the conditions of `Problem.IsYes` are therefore checked on
the instance read off the structure: `I ∈ ℐ`, `k > 1`, `thDen ≠ 0`, and the existence of
`S' ⊆ ⟦I⟧` with `|S'| = k` and `δ_sum-min(S') ≥ thNum / thDen`.

Isomorphism invariance comes from the invariance of `ncard`, of `bitRank` and of `binNum`
under isomorphisms. The library's `binNum_equiv` and `ncard_setOf_equiv` are used for this.

## Well-formedness (`Spec.wfSentence q`)

The well-formed structures are those whose `le` is a linear order. The first-order
sentence is the conjunction of reflexivity, transitivity, antisymmetry and totality of `le`.
It is written with the library's `fo%` syntax, and `Spec.realize_wfSentence` states its
meaning: `A ⊨ wfSentence q ↔ IsLinOrd le`.

This is the only well-formedness condition. Every linearly ordered structure carries an
instance under the reading above:

- every set of `pos`-elements gives a word;
- every set of `kBit`, `numBit` or `denBit` elements gives a natural number;
- every `neg` set gives a sign.

So no further junk needs to be excluded for a decoder to exist. Several structures may carry
the same instance, for example with `bit` on non-`pos` elements, `neg` on a subset of
elements, or extra elements carrying zero digits. All of them are read the same way.

The linear order also appears in `problem q`, so that `problem q` is meaningful on its own.
The conjunction `wellFormed q ⊓ problem q` is the problem on well-formed structures.

## The encoding (`Spec.encoding q`)

The universe of an instance `x` is `Fin (size x + 1)`, where `size` is `Problem.size`. The
relations are given by the computable `Spec.relB x`:

- `le a b` iff `a ≤ b` (the order of `Fin`);
- `pos a` iff `a < |I|`, so the `pos`-elements are the first `|I|` elements and the element
  `i` carries the `i`-th letter;
- `bit a` iff `I.getD a false`, i.e. the `a`-th letter of `I` (`false` past the end);
- `kBit a` iff `k.testBit a`, `numBit a` iff `thNum.natAbs.testBit a`, and
  `denBit a` iff `thDen.testBit a`, the binary digits at place value `2 ^ a`;
- `neg a` iff `thNum < 0`, for every element.

`encoding_size` holds by `rfl`. The declared size is `Problem.size`, as required.

**Size bounds.** The cardinality of the universe is `size x + 1`. Both bounds of
`Encoding` are linear: `card ≤ 1 · (size + 1)` and `size ≤ 1 · (card + 1)`.
`size x ≥ |I|`, `size x ≥ Nat.size k`, `size x ≥ Nat.size |thNum|`, and
`size x ≥ Nat.size thDen`. So the word fits in the universe, and every number is below
`2 ^ (size x + 1)`, which means its binary digits fit. The universe is never empty, since
`size x ≥ 1` (the sign bit of `thNum` is counted in `Problem.size`).

**Faithfulness** (`Spec.faithful`). On an encoded instance:

- `le` is the order of `Fin`, hence linear, so the structure is well-formed;
- the word read is `I`, by the library's `BinEnum` applied to the enumeration
  `Fin.castLE : Fin |I| → Fin (size x + 1)` of the `pos`-elements;
- the numbers read are `k`, `|thNum|` and `thDen`, by `binNum_fin_of_testBit`;
- the sign is that of `thNum`.

So `inst (encoding of x) = x`, and `IsYes q x ↔ (wellFormed q ⊓ problem q)(encoding of x)`.

## Unary versus binary, and capping

The task asks for a unary representation of a number, as the size of a marked set, wherever
the size bounds allow it. A capped unary one is allowed where capping does not change the
answer. Neither is possible here. Every number of the instance is written in binary.

- **`k`.** `Problem.size` counts `k` in binary (`Nat.size k`), following the paper, which
  does not say that `k` is unary for `DiversityImplicit` (Problem.NOTES.md, item 8). A unary
  `k` needs a universe of at least `k` elements. That is exponential in `Nat.size k` and
  violates `card_le` (cf. the library's `no_unary_encoding`). Capping `k` does not help.
  - `k > |⟦I⟧|` is a no-instance, so the answer is unchanged by replacing `k` with
    `min(k, |⟦I⟧| + 1)`.
  - But `|⟦I⟧|` is not bounded by a polynomial in the size of the instance. An implicit
    representation may denote an exponentially large set (in the paper's construction for
    Theorem 6.3, `⟦φ(x₁, …, xₙ)⟧` has at least `2ⁿ` elements).
  - So for `k` between a polynomial bound and `|⟦I⟧|`, the answer still depends on `k`,
    and no polynomial cap preserves the answer for all `q`.
- **`thNum`, `thDen`.** `Problem.size` counts both in binary. The threshold is compared with
  `δ_sum-min(S')`, a sum of values of an arbitrary rational ultrametric. No polynomial bound
  on the numerator or denominator preserves the answer, so they cannot be capped either.

The word `I` is not a number. It is represented letter by letter, one element per letter,
which is linear in `|I|`.

## The decoder (`Spec.decoding q`)

`Spec.decode S` works on a presented structure `S` (a `FinPresentation`, universe
`Fin S.card`). It is a computable `def`:

- If the presented `le` is a linear order (`linB`, a `decide` over `Fin S.card`), it
  returns the instance `instB S`. That instance is read exactly as `inst`, with `Finset`
  cardinalities and sums in place of `ncard`, `bitRank` and `finsum`:
  - `rankB` is the rank;
  - `numB` is the binary value;
  - `wordB` is the word;
  - the sign is `decide (∃ a, neg a)`.
- Otherwise it returns `none`.

Soundness (`decode_sound`) uses `instB S = inst (Fin S.card)` (`instB_eq`) and the
linearity of the order. Totality (`decode_total`) holds because a well-formed presentation
has a linear `le`, so `linB S = true`.

## Checks

The encoder and the decoder were run on small instances. The checks were:

- decoding the presentation of an encoded instance gives the instance back, for example
  `([true, false, true, true, false], 13, -7, 6)`;
- a presentation whose `le` is empty (not reflexive) decodes to `none`.

`scripts/check.sh` prints `CHECK PASSED`. `MainStatement` is stated, not proved.
