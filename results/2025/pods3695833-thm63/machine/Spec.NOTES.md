# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.3 of Arenas, Merkl, Pichler, Riveros (decision variant of
`DiversityImplicit[δ_sum-min]`) as

```lean
def MainStatement : Prop :=
  ∃ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
```

It says that for some fixed part `q : Problem.Param` (implicit schema `(ℐ, ⟦·⟧)` and an
ultrametric `u` over a common universe that admit an implicit ultrametric tree, with `u`
computable in polynomial time), the set of yes-instances of the decision problem is NP-hard.
NP-hardness is cslib-frontier's `Cslib.Complexity.NPHard`, i.e. `PolyTimeHard @NP`: every
problem in `NP`, under any encoding of its instances, reduces to it by a many-one reduction
computable in polynomial time on multi-tape Turing machines, with the instances of this
problem encoded by `Spec.enc`.

## The encoding `Spec.enc`

An instance `i = (I, k, thNum, thDen)` is sent to the tuple of its fields
(`Spec.fields i = (i.repr, i.k, i.thNum, i.thDen)`, in declaration order of
`Problem.Instance`), which is encoded with the library's standard combinators:

```lean
Spec.encFields = encPair encBits (encPair encNat (encPair encIntBin encNat))
```

| field | encoding | length |
|---|---|---|
| `repr` (the word `I`) | `encBits`: the word itself | `|I|` |
| `k` | `encNat`: binary, least significant bit first (`Nat.bits`) | `Nat.size k` |
| `thNum` | `encIntBin`: a sign bit (`true` for negative) followed by the binary magnitude | `Nat.size |thNum| + 1` |
| `thDen` | `encNat`: binary | `Nat.size thDen` |

`encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`. `frame` makes the first component
self-delimiting at the cost of doubling its length plus one bit. The tuple is right-nested,
so every component except the last (`thDen`) is framed. This is the layout produced by the
library's `enc_structure` command for a four-field record; it is written by hand with
`encPair` to keep the definition small. The encoding is computable: it is made of
computable list operations only.

Injectivity follows from the injectivity of `encFields` (an embedding in the library) and
of `Spec.fields` (a structure is determined by its fields).

## Choices

1. **Standard library encodings.** The manual asks to reuse `encBits`, binary `encNat`,
   `encPair`, etc. before defining a new representation. `encIntBin` is the library's
   binary sign-magnitude encoding of integers.
2. **Binary numbers.** `k`, `thNum` and `thDen` are written in binary, matching
   `Problem.size`, which counts their binary lengths (see Problem.NOTES.md, item 8: `k` is
   not given in unary for this result). The sign bit of `thNum` matches the `+ 1` in
   `Problem.size`.
3. **Field order.** The declaration order of `Problem.Instance`.
4. **Ill-formed instances are still encoded.** Instances with `I ∉ ℐ`, `k ≤ 1` or
   `thDen = 0` have encodings like any other instance; they are no-instances by
   `Problem.IsYes`. Not every bit string is the encoding of an instance; this is allowed by
   `NPHard`, which only reads the encodings of instances.

## Size bounds

`Spec.length_enc` computes the exact length:

`|enc i| = 2|I| + 1 + (2·size k + 1 + (2·(size |thNum| + 1) + 1 + size thDen))`,

while `Problem.size i = |I| + size k + (size |thNum| + 1) + size thDen`. Hence

* `enc_length_le`: `|enc i| ≤ 3 · (size i + 1)` (constants `c = 3`, `d = 1`);
* `size_le_enc`: `size i ≤ |enc i| + 1` (constants `c = 1`, `d = 1`).

So the encoding length and `Problem.size` are linearly related, and polynomial time in one
is polynomial time in the other.

## Axioms

`MainStatement`, `Spec.enc_length_le` and `Spec.size_le_enc` depend only on `propext`,
`Classical.choice` and `Quot.sound`. `MainStatement` is neither proved nor assumed.
