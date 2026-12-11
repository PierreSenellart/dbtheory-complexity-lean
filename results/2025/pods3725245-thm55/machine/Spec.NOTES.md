# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.5 of the published paper (Theorem 5.3 of the full version), "If L is
four-legged then RES_set(L) is NP-hard", as

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
```

`Cslib.Complexity.NPHard encB B` (cslib-frontier, `CslibFrontier/Computability/Complexity/Reduction.lean`)
says that every problem in `NP`, under any encoding of its instances, has a polynomial-time
many-one reduction to `B`, where "polynomial time" is measured with respect to `encB`. The quantifier
`∀ q` ranges over `Problem.Param`, i.e. over all four-legged languages `L` on a finite alphabet
`Fin n`. The statement gives one claim per language (data complexity), as the paper does.

## The encoding `Spec.enc`

An instance `I = (D, k)` (`D : Finset (ℕ × ℕ × ℕ)`, `k : ℕ`) is encoded as

```
enc I = encPair (encList encNat3) encNat (sortedFacts D, k)
      = frame (encList encNat3 (sortedFacts D)) ++ k.bits
```

using only the library's standard encoding combinators (`Turing.MultiTapeTM` namespace):

- `encNat n = n.bits`: the binary digits of `n`, least significant first (`0` is the empty word).
- `encNat3 (v, a, v') = frame (v.bits) ++ frame (a.bits) ++ v'.bits`: a fact, given as tail node,
  label index and head node, as the library's encoding of triples of natural numbers.
- `encList e [x₁, …, x_m] = frame (e x₁) ++ … ++ frame (e x_m)`: a list as the concatenation of its
  framed elements.
- `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`.
- `frame w` doubles every bit of `w` with a `true` marker and appends `false`
  (`frame w = [true, w₁, true, w₂, …, false]`), so `|frame w| = 2|w| + 1`, and a framed word can be
  separated from what follows it.

### Choices

- **Canonical order of facts.** `D` is a `Finset`, which has no order, and a computable encoder needs
  to list its elements. The facts are listed by `Finset.sort` in strictly increasing lexicographic
  order on `(v, a, v')` (compare the tail node, then the label, then the head node), via the key
  `factKey f = toLex (f.1, toLex f.2)` in `Lex (ℕ × Lex (ℕ × ℕ))`. The relation `FactLE` is
  this lexicographic `≤`; it is decidable, transitive, antisymmetric and total, as `Finset.sort`
  requires. Each set of facts thus has exactly one encoding, and the list has no repetitions.
- **Injectivity.** `enc` is an embedding: `encPair`, `encList` and `encNat3` are injective, and the
  sorted list determines `D` (`Finset.sort_toFinset`).
- **Binary numbers.** Node identifiers, label indices and `k` are all written in binary, matching
  `Problem.size`, which counts them in binary (see `Problem.NOTES.md`: the paper does not say `k` is
  unary). The label is the index of the letter, so a label outside the alphabet is still encoded;
  such instances are no-instances by `Problem.IsYes`.
- **Library encodings only.** The encoding is built from the library's existing `encNat`, `encNat3`,
  `encList`, `encPair`, so that it is the encoding the library's polynomial-time machinery works with
  for these types; no new bit-level format is introduced. The encoder is computable (it is compiled
  by `scripts/CheckSpec.lean`, and can be run with `#eval`).
- **Not every bit string is an encoding.** Strings that are not of the form `enc I` (malformed
  frames, or fact lists not strictly sorted) are not in the range of `enc`; `NPHard` is about the
  reduction's output `f a` as an instance, measured through `enc`, so this needs no convention.

## Size bounds

`Spec.length_enc` computes the length exactly:

```
|enc I| = 2 · Σ_{f ∈ D} (2 · |encNat3 f| + 1) + 1 + size(k),
|encNat3 (v, a, v')| = 2·size(v) + 1 + 2·size(a) + 1 + size(v'),
```

where `size = Nat.size` is the number of binary digits (`Nat.size_eq_bits_len`). With
`Problem.binLength n = max 1 (Nat.size n)`, so that `Nat.size n ≤ binLength n ≤ Nat.size n + 1` and
`1 ≤ binLength n`:

- `enc_length_le`, with `c = 18`, `d = 1`: each fact contributes at most
  `4b₁ + 4b₂ + 2b₃ + 5 ≤ 9 (b₁ + b₂ + b₃)` (the `b`'s are the `binLength`s, each at least 1), and is
  doubled by the outer frame; so `|enc I| ≤ 18 · size I + 1 ≤ 18 · (size I + 1)`.
- `size_le_enc`, with `c = 1`, `d = 1`: each fact contributes at least
  `size(v) + size(a) + size(v') + 3 ≥ b₁ + b₂ + b₃` to `|enc I|`, and
  `binLength k ≤ size(k) + 1`; so `size I ≤ |enc I| + 1`.

Thus the encoding length and `Problem.size` are linearly related, and polynomial time in `|enc I|`
is polynomial time in `Problem.size I`.

## Auxiliary declarations

`Spec.factKey`, `Spec.FactLE` (with its order instances), `Spec.sortedFacts`, `Spec.encData`, and the
lemmas `factKey_injective`, `enc_apply`, `length_encList`, `length_encNat3`, `length_enc`,
`size_le_binLength`, `one_le_binLength`, `binLength_le` serve the definition of `enc` and the two
size bounds. All are proved in full; the only axioms used are `propext`, `Classical.choice` and
`Quot.sound`. `MainStatement` is stated, not proved or assumed.
