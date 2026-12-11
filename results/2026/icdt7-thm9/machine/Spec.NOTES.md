# Notes on `Spec.lean`

`Spec.lean` encodes the instances of `Problem.Instance` as bit strings (`Spec.enc`). It proves
that the encoding length and `Problem.size` are polynomially related (`Spec.enc_length_le`,
`Spec.size_le_enc`), and it states Theorem 9 of the paper as `MainStatement`:

    def MainStatement : Prop :=
      Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat Problem.count

This says that `Problem.count`, the number of weight vectors `u ∈ {0,1}^m` for which row 1
precedes row 2 in `rSum(M ∘ u)`, is #P-hard under metric (one-query, polynomial-time)
reductions. Instances are encoded by `Spec.enc`, and the output count is encoded in binary
by `encNat`. That count is the precedence probability times `2^m`.

## The encoding

`Spec.enc` is built only from encodings already in cslib-frontier
(`Turing.MultiTapeTM`, module `.../MultiTape/Encodings/`):

- **Rational entries**: `encRat q` is `encPair encIntBin encNat (q.num, q.den)`. That is the
  framed signed-binary numerator (one sign bit, then the little-endian binary digits
  `Nat.bits` of `|num|`), followed by the little-endian binary digits of the denominator.
  `q` is in lowest terms with `den > 0`, since Lean's `ℚ` is normalized. This is the paper's
  convention (Section 2): "every number is represented as a pair (a, b), standing for the
  rational number a/b, where a and b are integers in a binary representation". It also matches
  the hypothesis of Theorem 9 that M is encoded in binary. Its length is
  `2·size|num| + size(den) + 3` (`length_encRat`).
- **Columns**: `Spec.encColumn = encPair encRat encRat`. A column `(M[1][j], M[2][j])` is
  encoded as the framed encoding of the first-row entry, followed by the encoding of the
  second-row entry.
- **Instances**: `Spec.enc = encList encColumn`. This is the concatenation of the framed
  encodings of the columns in order `j = 1, …, m`. Here `frame w` writes each bit `b` of `w`
  as `true, b` and ends with `false`, so its length is `2·|w| + 1`. The number of columns `m`
  is not written explicitly, because it is determined by the list.

`enc` is injective, being built from the library's embeddings. It is a computable definition
(the check compiles it), and it can be evaluated with `#eval`.

## Choices

1. **Library encodings instead of a custom one.** `encList`, `encPair`, `encRat`,
   `encIntBin` and `encNat` are the library's standard binary encodings of lists, pairs,
   rationals, integers and naturals. Their decoding and polynomial-time capabilities
   (`ListEncoding`, `PairEncoding`) are already established in the library. A custom
   bit-level format would only add an encoding whose machine-level properties are unproved.
2. **Column-major order.** The encoding follows `Problem.Instance`, which is a list of
   columns. Every bit string in the image is therefore a well-formed 2 × m matrix.
   Row-major order would differ only by a polynomial-time permutation.
3. **The distribution Π is not encoded.** As `Problem.NOTES.md` explains, Π is fixed to the
   uniform distribution on `{0,1}^m` and is determined by `m`. `Problem.size` counts one unit
   per column for it. The encoding of a column has at least 27 bits (each `encRat` has at
   least 4 bits), which absorbs this unit. If Π were written explicitly, with pairs `(0, 1/2)`
   and `(1, 1/2)` per column, the encoding would change only by a constant factor per column
   and could be computed from the current one in polynomial time, and conversely.
4. **Binary, not unary, numbers.** Theorem 9 is about the binary encoding of M, and `encRat`
   is binary. (When M and the weights in Π are integers encoded in unary, the paper shows
   that the problem is solvable in polynomial time, so the binary encoding is essential.)
5. **Output encoding.** The count is a natural number, encoded with `encNat` (binary), as
   `MainStatement` requires. Metric reductions recover the counted #P function from the input
   and this binary count in polynomial time.

## Size bounds

Write `size` for `Nat.size` (binary length, `size 0 = 0`) and `bitLength n = log₂ n + 1`
(`bitLength 0 = 1`), as `Problem.lean` uses. Then `size n ≤ bitLength n ≤ size n + 1`
(`Spec.size_le_bitLength`, `Spec.bitLength_le_size_add_one`). Therefore, for every rational
`q`:

    ratSize q ≤ (encRat q).length ≤ 3 · ratSize q

(`Spec.ratSize_le_length_encRat`, `Spec.length_encRat_le_ratSize`). A column `(a, b)` has an
encoding of length `2·(2·|encRat a| + 1 + |encRat b|) + 1`. This is at most
`12·(ratSize a + ratSize b + 1)` and at least `ratSize a + ratSize b + 1`. Induction on the
list of columns then gives linear bounds both ways:

- `Spec.enc_length_le_linear : (enc i).length ≤ 12 · size i`, hence `enc_length_le` with
  `c = 12`, `d = 1`;
- `Spec.size_le_enc_length : size i ≤ (enc i).length`, hence `size_le_enc` with `c = 1`,
  `d = 1`.

All of these are proved without `sorry`. They use only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). `MainStatement` is stated and is neither proved nor
assumed.
