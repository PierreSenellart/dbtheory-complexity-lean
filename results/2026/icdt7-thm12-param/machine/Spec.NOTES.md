# Notes on `Spec.lean`

`Spec.lean` states Theorem 12, first claim, with `k` a parameter (Standke, Tziavelis,
Gatterbauer, Kimelfeld, *The Importance of Parameters in Ranking Functions*, ICDT 2026), for the
problems `Problem.count q` defined in `Problem.lean`:

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)
```

For every value `q` of the fixed part (the ranking function, one of `r^asc_Max`, `r_Sum`,
`r_Lex`, and `k ≥ 1`), every function in #P, under any encoding of its instances, reduces to
`Problem.count q` by a metric reduction in the library's sense
(`Cslib.Complexity.MetricReducible`). Such a reduction is a polynomial-time map to instances of
`Problem.count q`, encoded by `Spec.enc`, plus one polynomial-time recovery map that reads the
original input together with the answer, encoded in binary by `Turing.MultiTapeTM.encNat`.
The task fixes the form of this statement. `MainStatement` is neither proved nor assumed.

## The encoding `Spec.enc`

An instance `⟨M, i⟩` (a matrix `M` with `{0, 1}` entries, given as a list of rows of `Bool`,
and a row number `i : ℕ`) is written as a bit string. Each data bit is written as a pair
`true, b`, and the markers are pairs that begin with `false`:

| Part | Bits |
|---|---|
| an entry `b` of a row | `true, b` |
| end of a row | `false, false` |
| end of the matrix | `false, true` |
| row number `i` | its binary digits `Nat.bits i`, least significant first (as in `encNat`), each as `true, b`, up to the end of the string |

So `encode ⟨M, i⟩ = encRows M ++ encBits (Nat.bits i)`. For example, `⟨[[1,0],[0,1]], 2⟩`
is written `11 10 00 10 11 00 01 10 11`. Here `2 = 0b10` is written with its low bit first.

### Choices

- **Instances are written down exactly as they are, including ill-formed ones.** The encoding
  is defined on all of `Problem.Instance`: rows of different lengths and row numbers outside
  `{1, …, n}` are encoded as well. On those instances `Problem.count` is `0`, as
  `Problem.lean` defines. A well-formedness check against the encoding is not needed for
  `enc` to be an embedding.
- **The pair-of-bits scheme is self-delimiting.** Each bit of data is doubled, with a marker
  bit in front. This makes rows, the end of the matrix and the row number unambiguous without
  length prefixes, and the encoding is decodable in a single left-to-right pass. The row number
  comes last, so it needs no terminator.
- **Row number in binary.** `i` is written in binary (`Nat.bits`, the digits of `encNat`), as
  `Problem.size` measures it by `Nat.size i`. `i = 0` is written as the empty string.
- **The distribution `Π` is not written.** It is the uniform distribution on `{0, 1}^m`. It is
  determined by `m`, which is the length of the first row. As in `Problem.lean`, it is not part
  of `Problem.Instance`. `Problem.size` still counts its `2m` constant-size value–probability
  pairs, and the bounds below account for that.
- **The fixed part is not encoded.** The ranking function and `k` are part of `q`, not of the
  instance.
- **The answer is encoded by `encNat`.** The task dictates this: it is the library's binary
  encoding of natural numbers. `Problem.NOTES.md` explains how the count `2^m · (E + 1)`
  determines the expectation `E`, through polynomial-time maps.

### Injectivity

`Spec.encode_injective` proves injectivity through three cancellation lemmas:

- `encBits_append_false_inj`: `encBits l ++ false :: s` determines `l` and `s`. The first `false`
  at an even position marks the end of the data.
- `encRows_append_inj`: `encRows M ++ t` determines `M` and `t`. After a pair starting with
  `false`, the second bit tells apart the end of a row (`false`) and the end of the matrix
  (`true`).
- `encBits_inj`, followed by the injectivity of `encNat` (`Nat.bits`) for the row number.

### Length bounds

`Spec.enc_length` gives the length exactly:

`|enc x| = 2·(number of entries) + 2·n + 2 + 2·Nat.size i`.

Recall that `Problem.size x = (number of entries) + n + 2·m + Nat.size i + 1`, and that
`m ≤ number of entries` (`numCols_le`, since `m` is the length of the first row). Both bounds
are linear, with `c = 2` and `d = 1`:

- `enc_length_le`: `|enc x| ≤ 2 · (size x + 1)`;
- `size_le_enc`: `size x ≤ 2 · (|enc x| + 1)`.

## What changed from the previous statement

The previous statement was rejected by the lint of the encoding
(`scripts/EncodingLint.lean`): its encoding uses `Nat.bits` and concatenation (`++`), which go
beyond writing the instance down, and it had no decoder. **The encoding is unchanged.**
`encBits`, `encRow`, `encRows`, `encode`, `enc`, the injectivity proof and the length bounds
are as before. The fault is removed by the second route that the check offers: the statement
now gives a decoder, `Spec.dec`, with `Spec.dec_enc`. Writing the instance through the
library's encodings would remove the fault too, but it would change the encoding, so it was
not done.

## The decoder `Spec.dec`

```lean
def Spec.dec : List Bool → Option Problem.Instance
theorem Spec.dec_enc : ∀ i : Problem.Instance, Spec.dec (Spec.enc i) = some i
```

- **`Parse`.** `decAux` reads a suffix of a code word as one of two forms:
  - `num l` is the suffix `encBits l`, the digits of the row number only;
  - `mat M l` is the suffix `encRows M ++ encBits l`, rows, then the end-of-matrix marker,
    then the digits.
- **`decAux : List Bool → Option Parse`** is one structural recursion over the word that reads
  two bits per step. The case analysis is on the first pair and on the result for the rest:
  - `true, b` puts `b` in front of the digits (`num l ↦ num (b :: l)`) or in front of the
    first row (`mat (r :: M) l ↦ mat ((b :: r) :: M) l`);
  - `false, false` starts a new, empty first row (`mat M l ↦ mat ([] :: M) l`);
  - `false, true` is the end-of-matrix marker (`num l ↦ mat [] l`);
  - the empty word is `num []`;
  - every other case, such as a single bit left over or a pair that does not fit the result
    for the rest, is `none`.

  There is one recursive call on each path. Its result is used once, under constructors only.
- **`bitsToNat l = l.foldr Nat.bit 0`** turns the digits, least significant first, back into a
  number. Its step uses the accumulator once, under `Nat.bit`. It inverts `Nat.bits`
  (`bitsToNat_bits`, by binary induction with `Nat.bits_append_bit`).
- **`dec w`** returns `⟨M, bitsToNat l⟩` when `decAux w = some (mat M l)`, and `none`
  otherwise.
- **Words that are not codes.** `dec` is only required to invert `enc`. A word whose digits
  for the row number end in `false` decodes to an instance whose code is a different word.
  This is allowed: `dec` is a left inverse of `enc`, not a check that a word is a code.
- **Proof of `dec_enc`.** It uses three lemmas:
  - `decAux_encBits`: `decAux (encBits l) = some (num l)`;
  - `decAux_encBits_append`: a row and an end-of-row marker in front of a suffix read as
    `mat M l` give `mat (r :: M) l`;
  - `decAux_encRows`: `decAux (encRows M ++ encBits l) = some (mat M l)`, by induction on `M`.

  Together with `bitsToNat_bits` these give the result.
- **No budget, no bound theorems.** The decoder uses no `Coding.Budget.fix` and no theorem of
  `Spec.Bound`. Both of its recursions are structural, and the time lint
  (`scripts/EncodingTimeLint.lean`) accepts them as they are (`RECOK dec Spec.decAux`, no
  flag).

## Computability

`Spec.enc` and `Spec.dec` are computable definitions. They are built from structural
recursion on lists (`encBits`, `encRows`, `decAux`), `Nat.bits`, and `List.foldr` with
`Nat.bit`. None of them is declared `implemented_by`, `extern`, `opaque` or `partial`. All
proofs in `Spec.lean` are complete and use only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). `MainStatement` is neither proved nor assumed.
`scripts/check.sh` prints `CHECK PASSED`.
