# Notes on `Spec.lean`

`Spec.lean` states Proposition 4.1 of the paper ("`RES_set(aa)` is NP-hard") as

    def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}

with `Cslib.Complexity.NPHard` from `CslibFrontier.Computability.Complexity.Reduction`
(the `Set` version: every problem in `NP`, with any encoding of its instances, reduces
to the target by a function computable in polynomial time with respect to the source
encoding and `Spec.enc`). `MainStatement` is neither proved nor assumed.

## The encoding `Spec.enc`

An instance `I = (D, k)` is first mapped to the data
`toData I = (sortedFacts D, k) : List (ℕ × ℕ) × ℕ`, which is then written with the
library's standard encodings:

    enc I = encPair (encList (encPair encNat encNat)) encNat (toData I)

Concretely:

- `encNat n` is the binary expansion of `n`, least significant bit first
  (`Nat.bits`, of length `Nat.size n`; `0` is the empty word).
- `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`, where `frame w` doubles every bit
  of `w` with a `true` marker and ends with `false` (length `2|w| + 1`).
- `encList e [x₁, …, xₙ] = frame (e x₁) ++ … ++ frame (e xₙ)`.

So a fact `u -a-> v` becomes `frame (bits u) ++ bits v`, the database becomes the
concatenation of the framed fact words, and the instance word is the framed database
word followed by the bits of `k`.

### Choices

- **Library encodings.** Only existing library encodings are used (`encNat`,
  `encPair`, `encList`), following the manual's advice to reuse them; this is the
  same shape as the library's own graph problems with a bound (e.g. the
  feedback-arc-set instance, a graph paired with `k` in `encNat`).
- **Canonical order of facts.** `Instance.facts` is a `Finset`, which has no
  intrinsic order. To get a computable, injective encoding, the facts are listed in
  increasing lexicographic order of `(tail, head)` (`Finset.sort` on `ℕ ×ₗ ℕ`, via
  the embedding `factKey`). Each set of facts thus has exactly one encoding, and
  each fact appears once.
- **Label omitted.** The only letter is `a` (`Problem.Letter` has a single
  constructor), so the label carries no information and is not written; `factKey`
  is still injective on facts.
- **Binary numbers.** Node identifiers and `k` are written in binary, matching
  `Problem.size` (which counts `Nat.size` of each node and of `k`).
- **No explicit node set.** The domain is implicit, as in `Problem` (the nodes are
  those occurring in facts); no separate vertex list is written.
- **Computability.** `enc` is a plain (compiled) definition: `Finset.sort`,
  `Finset.map`, `Nat.bits` and the framing functions are all computable
  (checked by `scripts/CheckSpec.lean`, and e.g.
  `Spec.toData ⟨{(3, .a, 1), (1, .a, 2), (1, .a, 0)}, 5⟩ = ([(1, 0), (1, 2), (3, 1)], 5)`).

## Size bounds

`Spec.length_enc` gives the exact length:

    |enc (D, k)| = 2 · Σ_{(u,a,v) ∈ D} (4·size u + 2·size v + 3) + 1 + size k

(`size` = `Nat.size`), while `Problem.size (D, k) = Σ (1 + size u + size v) + size k + 1`.
Hence

- `enc_length_le`: `|enc I| ≤ 8 · (Problem.size I + 1)` (constants `c = 8`, `d = 1`);
- `size_le_enc`: `Problem.size I ≤ |enc I| + 1` (constants `c = 1`, `d = 1`).

Both are proved in full; the axioms used are only `propext`, `Classical.choice`,
`Quot.sound`.

## Auxiliary declarations in `Spec`

`factKey`, `sortedFacts`, `toData` (with injectivity lemmas `sortedFacts_injective`,
`toData_injective`), `length_encNat`, `sum_sortedFacts` (sum over the sorted list
equals the `Finset` sum) and `length_enc`.
