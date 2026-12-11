# Notes on `Spec.lean`

`Spec.lean` fixes a bit-string encoding `Spec.enc` of the instances of `Res_set(axb|cxd)`
(`Problem.Instance`), proves that its length is polynomially related to `Problem.size` in both
directions, and states Proposition 4.12 of the published paper (Proposition 4.13 of the full
version), "RES_set(axb|cxd) is NP-hard", as

```lean
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.NPHard encB B` means: every problem in `NP`, under any encoding of its instances,
reduces to `B` by a many-one reduction computable in polynomial time on a multitape Turing machine,
the reduction's output being written in the encoding `encB`. The NP-hardness in the paper is in
data complexity: the language `axb|cxd` is fixed and only `(D, k)` is the input. That is the case
here because the language is part of the definition of `Problem.IsYes`. `MainStatement` is neither
proved nor assumed.

## The encoding

All components are the library's encodings (`Turing.MultiTapeTM`), reused as the library's manual
asks ("Reuse `encBits`, `encBool`, binary `encNat`, unary `encUnary`, `encPair` and `encList`").

| Lean | Encodes | As |
|---|---|---|
| `encNat` (library) | a natural number | its binary digits, least significant first (`Nat.bits`); `0` is the empty word |
| `Spec.encLetter` | a letter of `Σ = {a, x, b, c, d}` | `encFinEnum`: unary rank in the fixed enumeration `a, x, b, c, d` (`a ↦ []`, `x ↦ [true]`, …, `d ↦ [true, true, true, true]`) |
| `Spec.encFact` | a fact `v --ℓ--> v'` | `encPair encNat (encPair encLetter encNat) (v, ℓ, v')`, i.e. `frame(bin v) ++ frame(unary ℓ) ++ bin v'` |
| `Spec.dbWords` | a database `D` | the finite set `{encFact f | f ∈ D}` of words, listed in increasing lexicographic order of `List Bool` (`Finset.sort`) |
| `Spec.encDb` | a database `D` | `encList encBits (dbWords D)`: the concatenation of the framed fact words |
| `Spec.enc` | an instance `(D, k)` | `encPair encDb encNat (D, k)`, i.e. `frame(encDb D) ++ bin k` |

Here `frame w` (library) writes every bit `b` of `w` as `true b` and ends with `false`, so framed
words can be concatenated unambiguously.

### Choices

- **Canonical order of facts.** A database is a `Finset`, which has no computable order of its
  elements (`Finset.toList` is noncomputable), and two different listings of the same set must
  not give two encodings, since `enc` is a function of the set. The facts are therefore listed in
  the lexicographic order of their encoded words, a linear order on `List Bool` available in
  Mathlib with decidable comparison, so `Finset.sort` computes it. Sorting the words rather than
  the facts avoids defining a linear order on `Problem.Fact` (which is `ℕ × Letter × ℕ`, whose
  `Prod` order is only partial). The encoded database equals `encList encFact` applied to the
  facts in that order. Since `encFact` is injective, the list of words determines the set.
- **Nodes in binary.** Node identifiers are written in binary (`encNat`), matching
  `Problem.size`, which charges each node its binary length `Problem.bitLength`.
- **Labels in unary over a fixed enumeration.** The alphabet is a fixed five-element type, so
  each label costs a constant number of bits (at most `4`, plus framing); `Problem.size` charges
  one unit for it. `encFinEnum` is the library's computable encoding of fixed finite types; the
  `FinEnum Problem.Letter` instance used is the enumeration `a, x, b, c, d` declared in `Spec`.
- **Threshold in binary.** `k` is written in binary (`encNat`), as `Problem.size` assumes
  (`bitLength k`). The threshold is a natural number with no upper bound, so a binary threshold is
  the standard reading of the input `k ∈ ℕ` of the paper's problem statement. Problem.lean
  accepts any `k`, including values larger than `|D|`, and they are encoded in the same way.
- **Field order.** The database comes first and the threshold last, following the field order
  of `Problem.Instance`. The last component of `encPair` is not framed, so `bin k` is unframed.
- **Injectivity.** `enc` is an embedding (`↪`): `encPair`, `encList`, `encNat`, `encFinEnum` are
  embeddings, `Finset.map encFact` is injective, and a sorted list determines its `Finset`
  (`Finset.sort_toFinset`).
- **Computability.** `enc` is a computable definition (it is compiled by the check script, and
  `#eval` runs on it); no `Classical` choice is used in the data.

## Size bounds (proved)

Write `factCost f = bitLength v + 1 + bitLength v'` for a fact `f = v --ℓ--> v'`, so that
`Problem.size (D, k) = Σ_{f ∈ D} factCost f + bitLength k`. With `|encNat n| = Nat.size n`
and `bitLength n = max 1 (Nat.size n)`:

- `|encFact f| = 2·size v + 1 + 2·|encLetter ℓ| + 1 + size v'`, hence
  `|encFact f| ≤ 12 · factCost f` and `factCost f ≤ |encFact f| + 1`;
- `|encDb D| = Σ_{f ∈ D} (2·|encFact f| + 1)` (`Spec.length_encDb`);
- `|enc (D, k)| = 2·|encDb D| + 1 + size k` (`Spec.length_enc`).

Consequently:

- `Spec.enc_length_le`: `|enc i| ≤ 50 · (size i + 1)` (constants `c = 50`, `d = 1`);
- `Spec.size_le_enc`: `size i ≤ |enc i| + 1` (constants `c = 1`, `d = 1`).

The encoding is thus linearly related to `Problem.size`, which makes polynomial time with respect
to `|enc i|` and with respect to `Problem.size i` the same notion.

## Auxiliary declarations

`Spec.encLetter`, `Spec.encFact`, `Spec.dbWords`, `Spec.encDb`, `Spec.factCost` and the lemmas
`Spec.dbWords_injective`, `Spec.length_encNat`, `Spec.length_encLetter_le`,
`Spec.length_encFact`, `Spec.length_encFact_le`, `Spec.factCost_le`, `Spec.length_encDb`,
`Spec.length_enc` and `Spec.size_eq` are helpers for the definition of `enc` and for the two
size bounds.
