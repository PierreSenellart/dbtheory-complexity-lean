# Notes on `Spec.lean`

`Spec.lean` states Theorem 4.1, item (2) of the paper (Theorem 1, item 1 of the full
version): *k-Minimum Sufficient Reason({0,1}, D_H) is NP-hard, for every fixed odd integer
k ≥ 1*, as

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
```

`Cslib.Complexity.NPHard encB B` (cslib-frontier, `CslibFrontier/Computability/Complexity/Reduction.lean`)
says that every problem in `NP`, with any encoding of its instances, reduces to `B` by a
many-one reduction computable in polynomial time by a multitape Turing machine, with the
instances of `B` encoded by `encB`. The quantifier `∀ q` ranges over `Problem.Param`, the odd
natural numbers `k`, so the statement is made for every fixed odd `k`, one problem per `k`,
as in the paper. `MainStatement` is neither proved nor assumed.

## The encoding `Spec.enc`

An instance `I = (n, S⁺, S⁻, x, ℓ)` is encoded in two steps.

1. **To a non-dependent tuple** (`Spec.toRaw`). `I` is sent to
   `(n, L⁺, L⁻, bits x, ℓ) : ℕ × List (List Bool) × List (List Bool) × List Bool × ℕ`, where
   - `bits v = [v 0, v 1, …, v (n-1)]` (`List.ofFn v`) is the list of the `n` components of a
     vector `v : Fin n → Bool`, in the order of the paper's components `1, …, n`;
   - `L⁺ = Spec.sortedVecs S⁺` is the list of the bit lists of the vectors of `S⁺`, each listed
     once, in strictly increasing lexicographic order with `false < true` (Mathlib's
     `LinearOrder (List Bool)`, via `Finset.sort`); `L⁻ = Spec.sortedVecs S⁻` likewise.
2. **To bits** (`Spec.encRaw`), with the library's encodings:
   `encPair encNat (encPair (encList encBits) (encPair (encList encBits) (encPair encBits encNat)))`.
   - `encNat`: a natural number by its binary digits, least significant first (`Nat.bits`,
     `Nat.size m` bits; `0` is the empty word). Used for `n` and `ℓ`.
   - `encBits`: a bit list as itself. Used for `bits x` and for each vector of `L⁺`, `L⁻`.
   - `encList encBits`: a list as the concatenation of its framed elements.
   - `encPair e₁ e₂`: the framed first component followed by the second. `frame w` writes each
     bit `b` of `w` as `true, b` and ends with `false`, so it has length `2|w| + 1`.

`Spec.enc I = encRaw (toRaw I)`. It is a computable definition (it is compiled by
`scripts/CheckSpec.lean`, and evaluates, e.g. with `#eval`).

**Injectivity** (`Spec.toRaw_injective`, together with the injectivity of `encRaw` from the
library). `n` and `ℓ` are read off directly; `bits` is injective (`List.ofFn_injective`); the
sorted list `sortedVecs s` has exactly the members of `s.image bits`, and `image bits` is
injective because `bits` is, so `sortedVecs` is injective.

## Length of the encoding

`Spec.length_enc` gives the exact length:

```
|enc I| = (2·size(n) + 1) + (2·|S⁺|(2n+1) + 1) + (2·|S⁻|(2n+1) + 1) + (2n + 1) + size(ℓ)
```

with `size = Nat.size`, the binary length. `Problem.size I = size(n) + (|S⁺| + |S⁻| + 1)·n +
size(ℓ)`. The two required bounds are proved in full, both linear (exponent `d = 1`):

- `Spec.enc_length_le`, with `c = 12, d = 1`: `|enc I| ≤ 12 · (Problem.size I + 1)`. The only
  point that needs care is that the framing costs `|S|·(4n + 2)` bits for a set `S`, and the
  `2|S|` part is not counted by `Problem.size` when `n = 0`. But for `n = 0` there is a
  single vector in `{0,1}^0`, so `|S| ≤ 1`; in general `|S| ≤ |S|·n + 1`
  (`Spec.card_le_mul_add_one`).
- `Spec.size_le_enc`, with `c = 1, d = 1`: `Problem.size I ≤ |enc I| + 1`, since every term of
  `Problem.size` appears in `|enc I|` at least once.

## Choices made

1. **Numbers in binary.** `n` and `ℓ` are written in binary (`encNat`), matching
   `Problem.size`, which counts their binary lengths (`Nat.size`); the paper gives no number in
   unary. `ℓ` is a natural number in `Problem.Instance`, so no sign is encoded.
2. **The dimension `n` is written explicitly**, as `Problem.Instance` stores it. It cannot always
   be recovered from the rest (e.g. when `x` is empty, `n = 0`), and storing it costs only
   `O(log n)` bits.
3. **Vectors as their `n` bits.** One bit per component, as `Problem.size` counts; component
   `i` of the paper is the `i`-th bit of the word.
4. **Sets as sorted lists without repetitions.** A `Finset` is unordered; to obtain a word
   computably and canonically, its members are listed in strictly increasing lexicographic
   order of their bit lists. Each member appears exactly once, so the encoding of a set has
   length `|S|·(2n+1)` and grows with the number of listed vectors, as `Problem.size` does (in
   particular, a set is not encoded by a characteristic vector over all of `{0,1}^n`, which
   would be exponentially long). The sets `S⁺` and `S⁻` are encoded independently, so a vector
   that lies in both sets appears in both lists, as in the input of the paper.
5. **Framing from the library.** Self-delimiting components use the library's `frame`
   (`encPair`, `encList`), which doubles their length plus one bit. This keeps the encoding a
   composition of existing library encodings (`encNat`, `encBits`, `encList`, `encPair`), as
   the library's manual recommends, at a constant-factor cost.
6. **Component order.** The tuple order `n, S⁺, S⁻, x, ℓ` is the field order of
   `Problem.Instance` (`n, pos, neg, x, ℓ`), right-nested with `encPair`, which is also the
   layout that the library's `enc_structure` command produces for a non-dependent structure.
   (`enc_structure` is not used directly because the fields `pos`, `neg` and `x` have types that
   depend on `n`; `Spec.toRaw` makes the tuple non-dependent first.)
7. **Not every word is an encoding.** `enc` is injective but not surjective (e.g. an unsorted
   list, a vector of the wrong length, or a malformed frame is the encoding of no instance).
   The reductions that `NPHard` quantifies over are functions into `Problem.Instance`, so the
   words they output are always in the image of `enc`.
