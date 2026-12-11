# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.3, first sentence, of Bienvenu, Figueira, Lafourcade, *Shapley
Revisited* (PODS 2025): "eval-#ms_ACQ is #P-hard under polynomial-time 1-Turing reductions, even
in the absence of constants", for the problem `Problem.count` of `Problem.lean` (query part of
the input, constant-free queries).

## The statement

```lean
def MainStatement : Prop :=
  Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat Problem.count
```

* **1-Turing reductions.** The paper (footnote 12 of the PODS version; the preliminaries of the full
  version) defines a 1-Turing reduction as a polynomial-time Turing reduction that makes a single
  call to the oracle. The library's `MetricReducible` is exactly this shape: a polynomial-time map
  `r` producing the single oracle query and a polynomial-time map `post` computing the answer
  from the original input and the oracle's answer (`f a = post (a, g (r a))`).
  `SharpPMetricHard encB encZ g` says that every function in #P, whatever encoding its instances
  have, reduces to `g` in this way. Both maps are polynomial-time multi-tape Turing machine
  computations relative to the given encodings.
* **Output encoding.** The count `#ms_q(D)` is a natural number. It is encoded in binary by the
  library's `encNat` (`Nat.bits`, least significant bit first), as the task prescribes. This is
  also the encoding the library uses for the values of #P functions.

## The encoding `Spec.enc`

Every piece is built from the library's encodings in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings`:

* `frame w` writes each bit `b` of `w` as `true, b` and ends with `false`. Its length is
  `2|w| + 1`, and it is self-delimiting.
* `encNat n = n.bits`: binary, least significant bit first, so `0` is the empty word.
* `encList e [x₁, …, xₖ] = frame (e x₁) ++ … ++ frame (e xₖ)`.
* `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`.

From these:

| Lean | Object | Encoding |
|---|---|---|
| `encAtom` | atom / fact `R(t₁,…,tₖ)` (`ℕ × List ℕ`) | `encPair encNat (encList encNat)`: `frame (bits R) ++ frame (bits t₁) ++ … ++ frame (bits tₖ)` |
| `encSchema` | schema (list of arities) | `encList encNat` |
| `encQuery` | query (list of atoms) | `encList encAtom`, in the order of the list |
| `dbWords` | database (finite set of facts) | the `Finset` of the facts' encodings `encAtom f`, sorted by `Finset.sort` under Mathlib's lexicographic order on `List Bool` (`false < true`, and a proper prefix comes before its extensions) |
| `encDb` | database | `encList encBits (dbWords D)`: the framed encodings of the facts, in that sorted order |
| `enc` | instance `⟨σ, q, D⟩` | `encPair encSchema (encPair encQuery encDb) (σ, q, D)` = `frame (encSchema σ) ++ frame (encQuery q) ++ encDb D` |

Choices and why they were made:

* **Library encodings.** The encoding uses only `encNat`, `encList`, `encPair` and `encBits`.
  These come with the library's Turing-machine capabilities (`ListEncoding`, `PairEncoding`), and
  they are the standard ones used across the library.
* **Binary numbers.** Relation names, arities, constants and variables are written in binary
  (`encNat`). This matches `Problem.size`, which counts their binary lengths (`bitLength`). A
  unary encoding would not be polynomially related to `Problem.size`.
* **Databases as sets.** A `Finset` has no order of its own, so one has to be chosen to make
  the encoding a function and injective. The facts are listed by sorting their *bit-string
  encodings* lexicographically. Mathlib's `LinearOrder (List Bool)` makes this computable without
  putting an order on `ℕ × List ℕ`. A `Finset` has no repetitions, so each fact appears exactly
  once. Injectivity holds because the sorted list determines the `Finset` of encodings
  (`Finset.sort_toFinset`), and `Finset.map encAtom` is injective.
* **Queries as lists.** `Problem.Query` is a list, so it is encoded in its given order, with
  repetitions. Two queries that differ only in atom order are different instances of
  `Problem.Instance`, so they get different encodings.
* **Schema included.** The instance carries its schema (see `Problem.NOTES.md`), so the schema is
  encoded too, as the list of its arities.
* **All instances encoded.** `enc` is defined on every `Problem.Instance`, including
  ill-formed ones (on which `Problem.count` is `0`) and those with a cyclic query. No
  well-formedness is enforced by the encoding.
* **Not every bit string is an encoding.** `enc` is an embedding (injective), not a bijection.
  This is what `SharpPMetricHard` requires.
* **Computability.** `enc` is a computable definition (compiled by the acceptance check).
  `Finset.sort` runs merge sort on the underlying multiset.

## Size bounds

The encoding is linear in `Problem.size` in both directions. Both theorems are proved in full
with exponent `d = 1`.

* `enc_length_le` (`c = 14`, `d = 1`): `|bits n| ≤ bitLength n` (`length_encNat_le`) and
  `1 ≤ bitLength n` give `|encAtom a| ≤ 3 · atomSize a`. Each framed list element costs
  `2|·| + 1`. Summing over the schema, query and database, plus the two frames of the triple,
  gives `|enc I| ≤ 14 · (size I + 1)`.
* `size_le_enc` (`c = 2`, `d = 1`): `bitLength n ≤ |bits n| + 1` (`bitLength_le`) gives
  `atomSize a ≤ 2 · |encAtom a|` and `bitLength n ≤ 2|bits n| + 1`. Summing gives
  `size I ≤ |enc I| ≤ 2 · (|enc I| + 1)`.

The auxiliary lemmas (`length_encList`, `length_encAtom`, `length_encDb`, `length_enc`, …)
compute the exact lengths of the encodings and are used only for these two bounds.
