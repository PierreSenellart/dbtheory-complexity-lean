# Notes on Spec.lean

`Spec.lean` defines a bit-string encoding `Spec.enc` of `Problem.Instance` and proves two size
bounds: the encoding is polynomially bounded by `Problem.size` and vice versa. It then states
Corollary 3 as

```lean
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.NPHard encB B` says that every problem in `NP`, under any encoding of its
instances, reduces to `B` by a polynomial-time many-one reduction. Polynomial time is measured on
multitape Turing machines, relative to the source encoding and to `encB`. The restriction
`z = O(n)` is not part of the encoding. As Problem.lean fixes it, it is the conjunct `z ≤ n` of
`Problem.IsYes`, so it belongs to the target set `{i | Problem.IsYes i}`.

## The encoding

For an instance `i = ⟨S, z⟩`:

```
enc i = frame (encList (encList encNat) (sortedStrings S)) ++ encIntBin z
```

This is `encPair encStrings encIntBin` applied to the pair `(sortedStrings S, z)`. All the pieces
come from the library's standard encodings (namespace `Turing.MultiTapeTM`):

| Part | Encoding | Library definition |
|---|---|---|
| A symbol `a : ℕ` | Binary digits of `a`, least significant first (`Nat.bits`); `0` is the empty word | `encNat` |
| A string `X : List ℕ` | The framed codes of its symbols, concatenated | `encList encNat` |
| The set `S` | Its strings in increasing lexicographic order; their framed codes, concatenated | `encList (encList encNat)` after `sortedStrings` |
| The threshold `z : ℤ` | Sign bit `decide (z < 0)`, then the binary digits of `|z|` | `encIntBin` |
| The instance | Framed code of the string list, then the code of `z` | `encPair` |

`frame w` writes every bit `b` of `w` as `true, b` and ends with `false`. This makes framed words
self-delimiting, so the concatenations above can be decoded uniquely.

## Choices

1. **Canonical order for the finite set `S`.** A `Finset` has no order of its own, so the encoding
   lists its strings with `Finset.sort` under Mathlib's lexicographic linear order on `List ℕ`
   (`List.instLinearOrder`, from `Mathlib/Data/List/Lex.lean`). Sorting is computable (merge
   sort), and it yields the same list for equal finsets, so `enc` is a function of the instance.
   `Spec.toPair_injective` proves the step is injective, using `Finset.sort_toFinset`. The
   lexicographic order is just one convenient canonical order. Any other computable linear order
   would encode the same information.
2. **Symbols in binary.** The alphabet is unbounded (`ℕ`), so each symbol is written in binary.
   This matches `Problem.size`, which charges `bits a = ⌊log₂ a⌋ + 1` per symbol. A unary
   encoding of symbols would not be polynomially related to `Problem.size`.
3. **Delimiters by framing.** Symbols, strings and the list of strings are delimited by the
   library's `frame`, as `encList` and `encPair` do. Each framed word costs `2·|w| + 1` bits.
   Because `encNat 0` is the empty word, a symbol `0` costs one bit (the frame terminator), and
   each string costs one more terminator bit. This corresponds to the per-symbol and per-string
   costs in `Problem.size`.
4. **Threshold in binary sign-magnitude.** `z` is any integer and is not assumed to be in unary, so
   it uses `encIntBin`: one sign bit plus `Nat.size |z|` magnitude bits. This matches
   `Problem.size`, which charges `1 + bits |z|`. Zero is `[false]`. Negative zero cannot occur
   because the sign is `decide (z < 0)`.
5. **Order of components.** The string list comes first and is framed. `z` comes last and is not
   framed, as `encPair` specifies. Framing the first component is enough for unique decoding.
6. **Non-codes.** `enc` is injective but not surjective. Bit strings that are not codes of an
   instance are not instances of the problem. `NPHard` quantifies over maps into
   `Problem.Instance`, whose cost is measured through `enc`, so non-codes play no role in
   `MainStatement`.
7. **Use of library encodings.** All the components are the library's own
   (`encNat`, `encList`, `encIntBin`, `encPair`, `frame`). These are the encodings for which the
   library provides polynomial-time certificates, such as `ListEncoding` and the `fun_prop`
   lemmas for pairs and lists.

## Size bounds

`Spec.length_enc` gives the exact length:

```
|enc i| = 2 · Σ_{X ∈ S} (2 · Σ_{a ∈ X} (2 · size a + 1) + 1) + 1 + (size |z| + 1)
```

Here `size = Nat.size` is the number of binary digits, with `size 0 = 0`. The two directions use
`size a ≤ ⌊log₂ a⌋ + 1 ≤ size a + 1` (`Spec.size_le_log`, `Spec.log_le_size`). Both bounds are
linear:

* `enc_length_le`, with `c = 12`, `d = 1`: `|enc i| ≤ 12 · (size i + 1)`.
* `size_le_enc`, with `c = 1`, `d = 1`: `size i ≤ |enc i| + 1`.

Both are proved in full. `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound`. `enc` is a computable definition. It is compiled by `scripts/CheckSpec.lean`, and
`#eval Spec.enc ⟨{[1,2],[0]}, -3⟩` runs and gives the same bit string as `{[0],[1,2]}`.
