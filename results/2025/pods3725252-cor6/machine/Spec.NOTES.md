# Notes on `Spec.lean`

`Spec.lean` states Corollary 6 of the paper ("MCS Counting is #P-complete, even
on binary strings") for the problem defined in `Problem.lean`:

```lean
def MainStatement : Prop := Cslib.Complexity.SharpPMetricComplete Spec.enc Problem.count
```

The statement is not proved and not assumed.

## The encoding `Spec.enc`

`Spec.enc : Problem.Instance ↪ List Bool` is the library's list encoding
`Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits`, applied to the
instance `S = [S₁, …, S_k]` (a `List (List Bool)`):

- Each string `Sᵢ` is first encoded by `encBits`, which is the identity on
  `List Bool`. A binary symbol is already a bit, so no alphabet encoding is
  needed.
- Each encoded string is then *framed* (`Turing.MultiTapeTM.frame`): every bit
  `b` becomes the pair `[true, b]`, and the string ends with the single bit
  `[false]`. So `Sᵢ = b₁ ⋯ bₘ` becomes `1 b₁ 1 b₂ ⋯ 1 bₘ 0`.
- The framed strings are concatenated in the order of the list.

Injectivity comes from the library (`encList` is an embedding). A framed word
followed by anything determines both parts (`frame_append_inj`). Empty strings
are encoded as `0`, so the number of strings and the position of every empty
string can be recovered. The encoder is a plain computable definition
(`List.flatMap` of `frame`).

### Length

`Spec.enc_length` proves `(enc S).length = 2 * Σᵢ |Sᵢ| + k`. Since
`Problem.size S = Σᵢ |Sᵢ| + k`, it follows that

- `Problem.size S ≤ (enc S).length ≤ 2 * Problem.size S`.

These give `Spec.enc_length_le` (with `c = 2`, `d = 1`) and `Spec.size_le_enc`
(with `c = 1`, `d = 1`). The encoding length is linear in the paper's measure
`‖S‖ = Σᵢ |Sᵢ|` plus the number of strings, so "polynomial in the encoding
length" and "polynomial in `‖S‖ + k`" mean the same thing.

## Choices

1. **Library encoding instead of a custom one.** `encList encBits` is the
   standard encoding of lists of bit strings in cslib-frontier. It is also used
   elsewhere in the library, and the library has the list operations (head,
   tail, emptiness test) on it as polynomial-time primitives (its
   `ListEncoding` instance). Using it means the meaning of "polynomial time on
   instances" is the library's usual one.
2. **No alphabet encoding.** The alphabet is `Bool` (see `Problem.NOTES.md`),
   so each symbol is written as one bit (`encBits` is the identity). The frame
   doubles each bit to tell data bits from the end-of-string marker. This is
   a constant factor only.
3. **Order and duplicates.** The instance is a list, so the encoding records
   the order of the strings and keeps duplicates, as `Problem.Instance` does.
4. **Completeness notion.** `MainStatement` uses `SharpPMetricComplete`, as
   the task fixes:
   - membership: `Problem.count ∈ Cslib.Complexity.SharpP Spec.enc`. There is a
     polynomial `p` and a polynomial-time verifier `V` on
     `encPair Spec.enc encBits` such that `count S` is the number of
     certificates of length `p ((enc S).length)` that `V` accepts with `S`;
   - hardness: `SharpPMetricHard Spec.enc encNat Problem.count`. Every function
     in #P, under any encoding of its instances, reduces to `Problem.count` by
     a metric reduction. That is a polynomial-time query map to instances
     (encoded by `Spec.enc`) and a polynomial-time recovery map that reads the
     original input and the answer of `Problem.count`. Natural numbers are
     encoded by `encNat`.
5. **Instances with no string and with empty strings.** These are the
   definitions from `Problem.lean`: `count [] = 0`, and an instance with an
   empty string has count 1. The encoding treats them like any other instance:
   `enc [] = []`, and an empty string is encoded as `[false]`.
