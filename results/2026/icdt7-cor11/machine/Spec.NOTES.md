# Notes on `Spec.lean`

`Spec.lean` states Corollary 11 of Standke, Tziavelis, Gatterbauer, Kimelfeld, *The Importance
of Parameters in Ranking Functions*, for the uniform distribution on {0,1}^m:

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)
```

`q` ranges over every value of the fixed part `Problem.Param`: `kendallTau`, `hamming`,
`position`, and `topK k` for every `k ≥ 1`. The answer `Problem.count q I` is a natural number,
encoded in binary by the library's `encNat`, as the required statement prescribes.
`Problem.NOTES.md` gives the polynomial-time correspondence between this number and the rational
expected value.

## The encoding `Spec.enc`

An instance `I` is first mapped to the pair `(I.matrix, I.row)` (`Spec.toData`, which is
injective). The pair is then encoded with the library's encoders from
`Turing.MultiTapeTM`:

| Component | Encoder | Bits |
|---|---|---|
| integer `z` | `encIntBin` | sign bit `z < 0`, then the binary digits of `|z|`, least significant first (`0` is `[false]`) |
| entry `(a, b)` | `Spec.encEntry = encPair encIntBin encIntBin` | `frame(enc a) ++ enc b` |
| row (list of entries) | `Spec.encRow = encList encEntry` | concatenation of the framed entry codes |
| matrix (list of rows) | `Spec.encMatrix = encList encRow` | concatenation of the framed row codes |
| row number `i` | `encNat` | binary digits of `i`, least significant first (`0` is `[]`) |
| instance | `Spec.encData = encPair encMatrix encNat` | `frame(encMatrix M) ++ encNat i` |

Here `frame w` is the library's self-delimiting code: each bit `b` of `w` becomes `true, b`, and
`false` closes the frame. Its length is `2 |w| + 1`.

`Spec.enc` is an embedding because `toData` and every library encoder are injective. All its
parts are ordinary computable definitions.

## Choices

1. **Library encoders only.** The encoding is built from the encoders that the library's
   complexity classes and reductions use (`encIntBin`, `encPair`, `encList`, `encNat`). It
   introduces no ad-hoc bit format.
2. **Integers in binary.** Each numerator and denominator is written in binary sign-magnitude
   form (`encIntBin`), as the corollary requires ("M is encoded in binary"). This matches the
   pair-of-binary-integers representation of rationals in Section 2 of the paper. Entries are
   not reduced, and the signs of the numerator and denominator are both kept, as in
   `Problem.Instance`.
3. **Matrix as a list of rows.** The matrix is encoded exactly as it is stored: a list of rows,
   each a list of entries. The dimensions n and m are not written separately because they can be
   read from the list structure.
4. **Malformed matrices are encoded too.** Ragged matrices and zero denominators get codes like
   any other instance, because `enc` must be defined on all of `Problem.Instance`. On these,
   `Problem.count` is `0`.
5. **The row number is always encoded.** It is part of every instance, including those of the
   global effects e_kτ and e_Ham, which ignore it. This follows `Problem.Instance`, which cannot
   depend on the parameter. It costs only its binary length.
6. **The fixed part is not encoded.** The effect function and `k` are fixed for each problem
   `Problem.count q`, and the distribution (uniform on {0,1}^m) is determined by m. None of them
   appears in the instance's code.
7. **Answer encoding.** `encNat` (binary) is used for the natural number `Problem.count q I`, as
   the required form of `MainStatement` prescribes.

## Size bounds

The encoding length is linear in `Problem.size` in both directions. Both bounds are proved with
exponent `d = 1`:

- `Spec.enc_length_le`: `(enc I).length ≤ 61 * (size I + 1)`. Each integer code has at most
  `intBits` bits. The framing at the entry, row and matrix levels multiplies lengths by at most a
  constant: at most 15 per entry, then a factor 2 for the row frame and a factor 2 for the
  matrix frame.
- `Spec.size_le_enc`: `size I ≤ (enc I).length + 1`. Each `intBits z` is at most one more than
  the length of `encIntBin z`. The per-row delimiter of `size` is paid for by the frame
  terminator of the row. `natBits i` is at most `Nat.size i + 1`.

Here `(enc I).length = 2 * (encMatrix I.matrix).length + 1 + Nat.size I.row` (`Spec.length_enc`).
