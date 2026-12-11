# Notes on `Spec.lean` (Lemma 7.3)

`Spec.lean` defines a bit-string encoding `Spec.enc` of the inputs `Problem.Instance` and
proves that its length and `Problem.size` are polynomially related, in both directions. It
then states `MainStatement`: for every value `q : Problem.Param` of the fixed part (an
aggregate operator with a bounded descending chain and the constants `c₁`, `c₂`), the set
`{i | Problem.IsYes q i}` is NP-hard (`Cslib.Complexity.NPHard`) with respect to `Spec.enc`.
`MainStatement` is stated only. It is neither proved nor assumed.

## The encoding

Every piece is built from encodings that the library already provides (in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/`), as its manual
recommends. No new bit-level representation is introduced.

| Lean | Encodes | Definition |
|---|---|---|
| `encNat` (library) | `ℕ` | binary digits, least significant first (`Nat.bits`); `0` is the empty word |
| `encRat` (library) | `ℚ` | `encPair encIntBin encNat (q.num, q.den)`: the reduced numerator (sign bit, then binary magnitude) and the denominator |
| `frame` (library) | a word `w` | every bit `b` of `w` becomes `true b`, followed by one `false`; length `2·|w| + 1` |
| `encPair e₁ e₂` (library) | pairs | `frame (e₁ a) ++ e₂ b` |
| `encList e` (library) | lists | the concatenation of the framed codes of the elements |
| `encBits` (library) | `List Bool` | the word itself |
| `Spec.encFact₂` | an `S₁`- or `S₂`-fact `(a, b)` | `encPair encNat encNat` |
| `Spec.encFact₃` | a `T`-fact `(a, b, q)` | `encPair encNat (encPair encNat encRat)` |
| `Spec.sortedCodes e s` | a finite set `s` | the list of the code words `e x` for `x ∈ s`, sorted increasingly (`Finset.sort`) in the lexicographic order of `List Bool`, where `false < true` and a proper prefix comes first |
| `Spec.encFinset e` | a finite set | `encList encBits (sortedCodes e s)` |
| `Spec.encFields` | the tuple of fields | `encPair (encFinset encFact₂) (encPair (encFinset encFact₂) (encPair (encFinset encFact₃) (encList encRat)))` |
| `Spec.enc` | `Problem.Instance` | `encFields (I.s₁, I.s₂, I.t, I.bound)` |

So an input is the right-nested framed tuple `(S₁-facts, S₂-facts, T-facts, X)`, in the order
of the fields of `Problem.Instance`.

## Choices

1. **Library encodings.** Natural numbers, rationals, pairs and lists use the library's
   standard binary encodings `encNat`, `encRat`, `encPair` and `encList`. They are injective
   by construction and are the encodings that the library's polynomial-time tools work with.
2. **Constants in binary.** The non-numerical constants (natural numbers in `Problem.lean`)
   are written in binary, not unary. This matches `Problem.size`, which counts
   `⌊log₂ n⌋ + 1` bits for each one.
3. **Rationals.** A value in the numerical column of `T`, and each element of `X`, is
   written as its reduced numerator (signed, in binary) and its denominator (in binary).
   Negative values can be written, because `Problem.Instance` stores plain `ℚ`. Such
   inputs are no-instances by `Problem.IsYes`.
4. **Finite sets of facts.** A `Finset` has no order, so a canonical list must be chosen for
   the encoding to be a computable function. Each fact is first turned into its code word.
   The code words are then sorted increasingly in the lexicographic order of `List Bool`.
   Code words of distinct facts are distinct because the fact encodings are injective, so
   the sorted list has no repetitions and determines the set. This gives injectivity
   (`Spec.sortedCodes_injective`). Sorting code words, instead of facts, avoids having to
   choose a linear order on `ℕ × ℕ × ℚ`. Either way the result is a fixed canonical order.
5. **The multiset `X`.** `Problem.Instance` stores `X` as a list, `bound : List ℚ`, with its
   multiplicities. It is encoded as that list, in its given order, with
   `encList encRat`. Different orderings of the same multiset are different `Instance`
   values, so they get different codes. This is required for `enc` to be injective on
   `Problem.Instance`.
6. **Computability.** `Spec.enc` is a computable definition. `Finset.sort` is merge sort on
   the underlying multiset, and the other pieces are structural recursions. The
   `checkEncoderComputable` definition in `scripts/CheckSpec.lean` compiles it.
7. **Polynomial relation with `Problem.size`.** Both bounds are linear:
   * `Spec.enc_length_le` holds with `c = 20`, `d = 1`. Each framed code of a fact or of an
     element of `X` is at most `10` times its contribution to `Problem.size`, because
     `Nat.size n ≤ ⌊log₂ n⌋ + 1` and every contribution is at least `1`. The framing of
     the outer tuple doubles the lengths and adds `3` bits.
   * `Spec.size_le_enc` holds with `c = 1`, `d = 1`. The contribution of each fact or
     element to `Problem.size` is at most the length of its framed code, because
     `⌊log₂ n⌋ + 1 ≤ Nat.size n + 1` and every frame adds at least one bit per component.

   The exact length of an encoded finite set is the sum, over its elements, of
   `2·|code| + 1` (`Spec.length_encFinset`). The exact length of the whole encoding is
   `Spec.length_enc`.
8. **Statement.** `MainStatement` is written exactly as prescribed:
   `∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}`. It quantifies over every
   value of the fixed part `Problem.Param`, that is, every aggregate operator with a bounded
   descending chain and all constants `c₁`, `c₂`. `NPHard` is the library's hardness for
   `NP` under polynomial-time many-one reductions
   (`CslibFrontier/Computability/Complexity/Reduction.lean`).

## Checked

`scripts/check.sh` prints `CHECK PASSED`. `MainStatement`, `Spec.enc_length_le` and
`Spec.size_le_enc` depend only on `propext`, `Classical.choice` and `Quot.sound`.
Evaluating `Spec.enc` on the same set of facts listed in two different orders gives the
same word.
