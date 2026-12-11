# Notes on `Spec.lean`

`Spec.lean` fixes a bit-string encoding `Spec.enc : Problem.Instance ↪ List Bool`. It proves
that the encoding length and `Problem.size` are polynomially related, and states Lemma 6.1
(first sentence) of Im, Moseley, Ngo, Pruhs as

    def MainStatement : Prop := Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}

`MainStatement` is only stated. It is neither proved nor assumed.

## The encoding

The encoding is built entirely from the library's standard word encodings, found in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

- `encNat`: a natural number as its binary digits, least significant first (`Nat.bits`).
  The number 0 is the empty word.
- `frame w`: each bit `b` of `w` becomes `true, b`, and a final `false` is appended. Its
  length is `2·|w| + 1`, and it makes concatenations uniquely decodable.
- `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
- `encList e [a₁, …, a_m] = frame (e a₁) ++ … ++ frame (e a_m)`.

On top of these, `Spec.lean` defines:

| Object | Declaration | Encoding |
| --- | --- | --- |
| A set of variables `s : Finset ℕ` | `Spec.encFinset` | `encList encNat` of the elements of `s` in increasing order (`Finset.sort (· ≤ ·)`, via `Spec.finsetToList`) |
| A degree constraint `(X, Y)` | `Spec.encDC` | `encPair encFinset encFinset (X, Y)` |
| An entry `num / den` of `δ̂` | `Spec.encEntry` | `encPair encNat encNat (num, den)` |
| The fields `(n, DC, δ̂)` | `Spec.encFields` | `encPair encNat (encPair (encList encDC) (encList encEntry))` |
| An instance `I` | `Spec.enc` | `encFields (I.n, I.dc, I.delta)` |

Injectivity follows from the injectivity of the library encodings, together with
`Finset.sort_toFinset`, which says a finite set is recovered from its sorted list of elements.
All the definitions are computable. `Finset.sort` is a computable merge sort on the underlying
multiset. The check script compiles a definition that calls `Spec.enc`, and `#eval` of
`Spec.enc` on small instances returns bit strings.

## Size bounds

`Spec.length_enc` computes the exact length:

    |enc I| = 2·size(n) + 1 + 2·Σ_c (2·|encDC c| + 1) + 1 + Σ_p (2·|encEntry p| + 1)

where `|encDC (X,Y)| = 2·|encFinset X| + 1 + |encFinset Y|`,
`|encFinset s| = Σ_{x∈s} (2·size(x) + 1)`, and
`|encEntry (a,b)| = 2·size(a) + 1 + size(b)`. Here `size` is `Nat.size`, the number of binary
digits, so 0 has size 0.

`Problem.bitLength a = max 1 (Nat.size a)` satisfies
`Nat.size a ≤ bitLength a ≤ Nat.size a + 1`. Comparing term by term gives two linear bounds:

- `enc_length_le`: `|enc I| ≤ 16 · (size I + 1)`, with constants `c = 16, d = 1`.
- `size_le_enc`: `size I ≤ 2 · (|enc I| + 1)`, with constants `c = 2, d = 1`.

Both are proved in full. They use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Choices

1. **Library encodings rather than a custom bit format.** `encNat`, `encPair` and `encList`
   are the encodings that the library's NP-completeness developments use, for example for
   `SubsetSum` and `SetCover`, the latter through `encList (encList encNat)`. Numbers are
   therefore in binary, as in `Problem.size`.
2. **Finite sets as sorted lists.** A `Finset ℕ` has no canonical order, so it is written as
   the list of its elements in increasing order. That makes the encoding a function of the set
   alone and injective. Each element is framed, which costs `2·size(x) + 1` bits. This is
   within a factor 2 of the `bitLength x + 1` that `Problem.finsetSize` charges per element.
3. **Bounds `c_i` are absent.** `Problem.Instance` does not store them (see Problem.NOTES.md),
   so the encoding does not contain them either.
4. **Field order.** The order is `n`, then `DC`, then `δ̂`, the declaration order of
   `Problem.Instance`. The last component, the list of entries of `δ̂`, is not framed, as
   `encPair` prescribes.
5. **Ill-formed instances are encoded too.** `enc` is defined on every `Problem.Instance`,
   including instances with `X ⊄ Y`, `Y ⊄ [n]`, a wrong number of entries, or a zero
   denominator. Such instances are no-instances of `Problem.IsYes`. The encoding does not
   normalize fractions. `(1, 2)` and `(2, 4)` are different instances with different
   encodings, matching `Problem.Instance`, which stores the pair.
6. **Statement.** `MainStatement` is `Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}`,
   exactly as prescribed. It is membership in the library's `NP` for this encoding, together
   with polynomial-time many-one hardness for every NP problem under any encoding.
