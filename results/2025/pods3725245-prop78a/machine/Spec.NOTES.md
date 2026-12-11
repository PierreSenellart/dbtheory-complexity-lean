# Notes on `Spec.lean`: statement of Proposition 7.8 (first language)

`MainStatement` is the required top-level definition

    def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}

It says that every problem in `NP`, with any encoding of its instances, reduces to the
yes-instances of `RES_set(abcd|be|ef)` (`Problem.IsYes`) by a polynomial-time many-one
reduction (`Cslib.Complexity.PolyTimeReducible`). The problem's instances are encoded by
`Spec.enc`. This is the paper's claim that "RES_set(abcd|be|ef) is NP-hard" (Proposition 7.8 of
the published paper, Proposition 7.12 of the full version). `MainStatement` is only stated here.
It is neither proved nor assumed.

## The encoding `Spec.enc`

An instance `I = (D, k)` is encoded as

    enc I = encPair (encList encNat3) encNat (factList D, k)

where all the encoders come from the library (`Turing.MultiTapeTM`):

- **Numbers.** `encNat n` is `Nat.bits n`, the binary digits of `n` with the least significant
  digit first (`0` is the empty word). This is the library's standard binary encoding of `ℕ`.
- **Facts.** A fact `(u, x, v)` becomes the triple of naturals `(u, letterIndex x, v)` (`factTriple`).
  `letterIndex` numbers the letters `a, b, c, d, e, f` as `0, …, 5`. A triple is encoded by
  `encNat3 = encPair encNat (encPair encNat encNat)`. Here `encPair e₁ e₂ (p, q)` is
  `frame (e₁ p) ++ e₂ q`, and `frame w` writes each bit `b` of `w` as `true, b` and ends with
  `false`. So it is a self-delimiting encoding of length `2|w| + 1`.
- **The database.** `D` is a `Finset`, and a `Finset` has no order on its elements. The
  encoding fixes one. The facts are sorted in increasing lexicographic order of
  `(u, letterIndex x, v)`, which is `factKey`, with values in `ℕ ×ₗ ℕ ×ₗ ℕ`. The sort is
  Mathlib's `Multiset.sort`, which is a merge sort on the underlying list, so it is computable
  and does not depend on the representative. The sorted list (`factList D`) is encoded by
  `encList encNat3`: the framed encodings of its elements, concatenated.
- **The instance.** The fact list and the budget `k` are paired with `encPair`. The list is
  framed and comes first, and `k` follows in binary.

This is the same layout as the library's own graph problems, for example
`Cslib.Complexity.encFeedbackArcSet`: a list of numbers or tuples in binary, then the bound
`k` in binary through `encPair`.

**Injectivity.** `encPair` and `encList` are embeddings in the library. `factList` is
injective, because as a multiset `factList D` is the image of `D.val` under the injective
`factTriple` (`coe_factList`). `letterIndex` is injective.

**Computability.** `enc` is an ordinary computable Lean definition, and the check script
compiles it. Sorting gives the canonical form of the `Finset`.

## Size bounds

`Problem.size (D, k)` is `Σ_{(u,x,v) ∈ D} (bitLength u + 1 + bitLength v) + bitLength k`, where
`bitLength n = max 1 (Nat.size n)`. The proved identities are:

- `length_enc`: `|enc I| = 2 · Σ_{t ∈ D} factLen t + 1 + |bits k|`;
- `factLen_eq`: the framed fact `(u, x, v)` has length
  `factLen = 4·size u + 4·size(letterIndex x) + 2·size v + 5`. Here `size(letterIndex x) ≤ 3`.

From these:

- `enc_length_le` holds with `c = 35, d = 1`. Each fact costs at most
  `17 · (bitLength u + 1 + bitLength v)` per summand.
- `size_le_enc` holds with `c = 1, d = 1`, using `bitLength n ≤ Nat.size n + 1`.

So the encoding length and `Problem.size` are linearly related.

## Choices made, and why

- **Binary numbers, little-endian.** These are the library's `encNat`. Node names and `k` are
  written in binary, as in `Problem.size`. Since the bounds are linear, the encoding is
  polynomially equivalent to any reasonable encoding of `(D, k)`.
- **Letters as numbers `0..5` in binary.** This is a fixed-size code, at most 3 bits plus
  framing, so the fixed alphabet costs `O(1)` per fact. `Problem.size` counts it as one unit.
  The order `a < b < c < d < e < f` is the order in which the letters are declared in
  `Problem.Letter`. It only matters for the canonical sort.
- **Sorting order.** The lexicographic order on `(tail node, letter index, head node)` was
  chosen. Any computable total order would work. It is used only to make the encoding a
  function of the `Finset`.
- **Facts as triples rather than separate lists.** The database is a flat list of labeled edges,
  matching the paper's `D ⊆ V × Σ × V`. Nodes are not listed separately. A node occurs only
  through the facts that mention it, as in `Problem.Instance`.
- **No validity conditions.** Every `Problem.Instance` has an encoding, and `enc` is not
  required to be surjective. Bit strings that are not encodings play no role in the definition
  of `NPHard`, which only concerns `Spec.enc` on actual instances.
