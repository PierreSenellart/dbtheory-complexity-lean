# Notes on `Spec.lean`

`Spec.lean` states Proposition 17, case 1 (published numbering; Proposition 16 in the full
version) as

```lean
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.NPHard encB B` (cslib-frontier, `Computability/Complexity/Reduction.lean`)
means: every problem in `NP`, with any encoding of its instances, reduces to `B` by a
polynomial-time many-one reduction (with respect to that encoding and `encB`). Here `B` is the
set of yes-instances `Problem.IsYes`, over all of `Problem.Instance`. Problem.lean already
restricts its instances to case 1: one attribute and a uniform Γ.
`MainStatement` is neither proved nor assumed.

## The encoding `Spec.enc`

`enc I` is the bit string of the tuple

```
(I.dist, I.gamma, I.cells, I.tau)
```

encoded with the library's standard encodings from `Turing.MultiTapeTM`:

```
encPair (encList (encList encRat))
  (encPair encFinsetNat
    (encPair (encList encNat) encRat))
```

| Field | Type | Encoding |
|---|---|---|
| `dist` | `List (List ℚ)` | `encList (encList encRat)`: the list of rows, each the list of its entries |
| `gamma` | `Finset ℕ` | `Spec.encFinsetNat`: its elements in increasing order, as `encList encNat` |
| `cells` | `List ℕ` | `encList encNat` |
| `tau` | `ℚ` | `encRat` |

Library conventions used:

* `encNat n` is the binary expansion of `n`, least significant bit first (`Nat.bits`), so it
  has `Nat.size n` bits (`0` is the empty word).
* `encIntBin z` is a sign bit followed by `encNat |z|`.
* `encRat q` is `encPair encIntBin encNat (q.num, q.den)`, the reduced numerator and the
  denominator. Its length is `2·size|num| + size den + 3`.
* `frame w` doubles every bit of `w` and ends with a terminator, so it has `2|w| + 1` bits.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* `encList e [a₁, …, aₖ] = frame (e a₁) ++ … ++ frame (e aₖ)`.

The encoding is injective because the library encodings are injective, sorting a finite set is
injective (`Finset.sort_toFinset`), and an instance is determined by its four fields
(`Spec.fields_injective`). It is a computable definition: `Finset.sort` and all the library
encodings are executable, and `#eval` on a sample instance returns its bit string.

### Choices made

1. **Library encodings.** I used the library's binary encodings (`encNat`, `encIntBin`,
   `encRat`, `encPair`, `encList`), as its manual recommends, so that statements and
   certificates about them apply directly. Every number is in binary, as in `Problem.size`.
   Nothing is in unary.
2. **Field order.** The tuple follows the declaration order of `Problem.Instance`:
   `dist`, `gamma`, `cells`, `tau`. It is right-nested, the same layout as the library's
   `enc_structure` command. I wrote the embedding by hand rather than with `enc_structure`
   because the field `gamma` is a `Finset`, for which the library has no standard encoding.
3. **Encoding of `Γ` (`Finset ℕ`).** A finite set has no canonical order. I encode it as the
   list of its elements in increasing order (`Finset.sort (· ≤ ·)`), which is a canonical,
   computable representative. Each element appears exactly once.
4. **Rationals.** `encRat` uses the reduced form (`q.num`, `q.den`, with `den > 0` and
   coprime), so each rational has exactly one code. This matches `Problem.ratBits`, which also
   measures the reduced numerator and denominator.
5. **No well-formedness in the encoding.** Every value of `Problem.Instance` has a code,
   including ill-formed ones: non-square or non-metric matrices, cells outside `M`, `τ ≤ 0`, or
   a consistent `D`. As Problem.NOTES.md specifies, these are no-instances of `IsYes`. The
   encoding does not exclude them.

## Size bounds

`Spec.length_enc` gives the exact length of `enc I`. Both directions are linear (`d = 1`):

* `Spec.enc_length_le` uses `c = 30`. Each number's code is at most three times its
  `natBits`/`ratBits` size. Framing at most doubles a word and adds one bit, and each row and
  list element costs a constant number of framing bits, which `size` covers because it charges
  at least one bit per number and per row.
* `Spec.size_le_enc` uses `c = 1`. Each number's `natBits`/`ratBits` is at most its code length
  plus one, which the framing bit covers. Each row's `+1` in `size` is covered by that row's
  frame terminator, and the final `+1` by the frame terminators of the tuple.

These rely on the following bounds:

* `natBits n ≤ |encNat n| + 1`
* `|encNat n| ≤ natBits n`
* `ratBits q ≤ |encRat q| ≤ 3 · ratBits q`

They are proved in full. Their axioms are `propext`, `Classical.choice` and `Quot.sound`.
