# Notes on `Spec.lean`

`Spec.lean` gives a bit-string encoding `Spec.enc` of `Problem.Instance`, proves that its
length and `Problem.size` are polynomially related (linearly, in fact), and states

    def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}

`Cslib.Complexity.NPHard` is the abbreviation in
`CslibFrontier/Computability/Complexity/Reduction.lean`: every problem in `NP`, with any
encoding of its instances, reduces to `{i | Problem.IsYes i}` by a function computable in
polynomial time on multitape Turing machines, relative to the encodings. (It is the
`Set` version, not the promise-problem `NPHard` of `Classes/Promise/Reduction.lean`.)
`MainStatement` is neither proved nor assumed.

## The encoding

All building blocks are the library's codecs from
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/`:

* `encNat n` — the binary digits of `n`, least significant first (`Nat.bits n`); length
  `Nat.size n` (the empty word for `0`).
* `encRat q` — `encPair encIntBin encNat (q.num, q.den)`: the framed sign-magnitude
  binary numerator, then the binary denominator. `q.num`/`q.den` are the reduced
  representation, so each rational has a single code. Length
  `2 · size |num| + size den + 3`.
* `frame w` — every bit of `w` preceded by `true`, then a closing `false`
  (length `2|w| + 1`); this is what makes concatenations uniquely decodable.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* `encList e l` — the concatenation of the framed codes of the elements.

From these, `Spec.lean` defines:

| Declaration | Encodes | Definition |
|---|---|---|
| `encAttr` | a label `A₁`/`A₂` | `A₁ ↦ [false]`, `A₂ ↦ [true]` (new, one bit; injectivity by cases) |
| `encCell` | a cell `(label, value)` | `encPair encAttr encNat` |
| `encRow` | a row of the distance matrix | `encList encRat` |
| `encMatrix` | the distance matrix `dist` | `encList encRow` |
| `encCells` | the database `cells` | `encList encCell` |
| `encTuple` | `(numPoints, dist, cells, tau)` | `encPair encNat (encPair encMatrix (encPair encCells encRat))` |
| `toTuple` | an instance as its tuple of fields | `I ↦ (I.numPoints, I.dist, I.cells, I.tau)` (injective by structure eta) |
| `enc` | an instance | `toTuple.trans encTuple` |

So `enc I` is `frame(encNat numPoints) ++ frame(encMatrix dist) ++ frame(encCells cells) ++
encRat tau`. It is a computable `def` (checked by `scripts/CheckSpec.lean`, which compiles
a definition using it), and injective as a composition of embeddings.

## Choices

* **Library codecs reused.** The only new codec is `encAttr`, for the two-element label
  type. The fields are combined with the right-nested `encPair` in declaration order, the
  same layout that the library's `enc_structure` command would produce; the embedding is
  written out by hand (`toTuple` composed with `encTuple`) instead of using that command.
* **Binary numbers.** Natural numbers (`numPoints`, cell values) and the numerator and
  denominator of rationals are in binary, matching `Problem.size`, which counts binary
  lengths. With a unary encoding the length would not be polynomially bounded in
  `Problem.size`.
* **Rationals by reduced numerator/denominator.** As `Problem.Instance` stores distances
  and `τ` as `ℚ`, the library's `encRat` is used directly.
* **Ragged matrices allowed.** The matrix is encoded as a list of rows of arbitrary
  lengths, so every value of `Problem.Instance` has a code, including malformed ones
  (wrong number of rows, rows of the wrong length, values out of range). Whether an
  instance is well formed is decided by `Problem.IsYes`, not by the encoding.
* **`numPoints` is encoded explicitly**, even though it is redundant for well-formed
  instances (it equals the number of rows), since it is a field of the instance and the
  encoding must be injective on all instances.

## Size bounds

The proved bounds are linear:

* `enc_length_le` with `c = 23`, `d = 1`: `(enc I).length ≤ 23 · (size I + 1)`.
  Per component: `2 · size(numPoints) + 1 ≤ 2 · bits(numPoints)`; each rational's code is
  at most twice its `ratSize`; each framed row costs at most `10 ·` its size
  `1 + Σ ratSize`; each framed cell `2 · (3 + size v) + 1 ≤ 4 · (2 + size v)`, i.e. at most
  four times its size `1 + bits v`.
* `size_le_enc` with `c = 1`, `d = 1`: `size I ≤ (enc I).length + 1`, since each
  component of `Problem.size` is at most the length of the corresponding framed code.

The auxiliary `rowSize` and `cellSize` are the per-row and per-cell summands of
`Problem.size` (`size_eq` checks this by `rfl`).
