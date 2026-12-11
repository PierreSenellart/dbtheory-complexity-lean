# Notes on `Spec.lean`

`Spec.lean` states Proposition 4.11 of *Resilience for Regular Path Queries: Towards a
Complexity Classification* ("Let L be a reduced language. If there is a gadget Γ for L, then
RES_set(L) is NP-hard") as

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
```

`Cslib.Complexity.NPHard encB B` (cslib-frontier, `Computability/Complexity/Reduction.lean`)
means that every problem in `NP`, with any encoding of its instances, reduces to `B` by a
function computable in polynomial time on multitape Turing machines with respect to the two
encodings. The quantifier `∀ q` ranges over `Problem.Param`, which holds an alphabet `Fin n`, a
language `L` over it, and proofs that `L` is reduced and has a gadget. So the statement covers
every language that satisfies the hypotheses of the proposition. Nothing is proved about
`MainStatement`, and nothing assumes it.

## The encoding `Spec.enc`

An instance `I = (D, k)` (`Problem.Instance`: a `Finset (ℕ × ℕ × ℕ)` of facts and `k : ℕ`) is
encoded with the library's standard building blocks (`Turing.MultiTapeTM` namespace):

1. **Numbers.** Every natural number uses `encNat`, its binary representation, least
   significant bit first (`Nat.bits`). This word has `Nat.size m` bits, so `0` is the empty word.
2. **Facts.** A fact `(v, a, v')` (tail, label, head) is the word
   `encFact (v, a, v') = encPair encNat (encPair encNat encNat) (v, a, v')`. This is
   `frame(bits v) ++ frame(bits a) ++ bits v'`, where `frame w` writes each bit `b` of `w` as
   `true, b` and ends with `false`. Its length is
   `2·size v + 1 + 2·size a + 1 + size v'`.
3. **Database.** A `Finset` has no order, so its facts must be listed in a canonical order for
   the encoding to be a function of the set. `factWords I` maps the facts to their words
   (`Finset.map encFact`) and sorts the resulting `Finset (List Bool)` by the lexicographic
   order on `List Bool` (`Finset.sort (· ≤ ·)`), with `false < true`. The order does not
   depend on any choice, and the list has no duplicates. The list is encoded with
   `encList encBits`, which writes each word framed, one after the other.
4. **Instance.** `enc I = encPair (encList encBits) encNat (factWords I, I.k)`: the framed
   database word followed by the binary representation of `k`. The last component needs no
   frame, since it runs to the end of the word.

`enc` is a computable `def`: `Finset.sort` is a computable merge sort on the underlying
multiset, and the order on `List Bool` is decidable. For example, `#eval` of `enc` on a
concrete instance runs, and the result does not depend on how the `Finset` literal was
written.

**Injectivity** (`encRaw_injective`). `encPair` is injective, so `enc I = enc J` gives
`factWords I = factWords J` and `I.k = J.k`. `(factWords I).toFinset = I.facts.map encFact`
(`Finset.sort_toFinset`), so the two mapped finsets are equal. `Finset.map` along the embedding
`encFact` is injective, so `I.facts = J.facts`.

## Size bounds

`Problem.size I` is the sum over facts of `bitLength v + bitLength a + bitLength v'`, plus
`bitLength k`, where `bitLength m = max (Nat.size m) 1`. `length_enc` computes

`|enc I| = 2·Σ_{f ∈ D} (2·|encFact f| + 1) + 1 + size k`.

The sum over the sorted list equals the sum over the finset because the list has no duplicates
and its elements are exactly the images of the facts (`List.sum_toFinset`, `Finset.sum_map`).

* `enc_length_le` uses `c = 14`, `d = 1`: `|enc I| ≤ 14·(size I + 1)`. Each fact costs at most
  `7·(bitLength v + bitLength a + bitLength v')` bits, since every `bitLength` is at least 1 and
  `Nat.size ≤ bitLength`.
* `size_le_enc` uses `c = 1`, `d = 1`: `size I ≤ |enc I| + 1`. This holds because
  `bitLength m ≤ Nat.size m + 1`, and the framing gives each fact at least
  `size v + size a + size v' + 3` bits.

So the encoding is linear in `Problem.size`, both ways. In particular, the binary length of `k`
matches the paper's convention that `k` is an integer given in binary, so `k` is not given in
unary.

## Choices

* **Library encodings only.** `encNat`, `encPair`, `encList` and `encBits` follow the
  manual's recommendation to reuse the standard representations ("Choose a model"). The library
  already has length lemmas for them (`length_encPair`, `length_encList`).
* **Binary numbers.** Domain elements, labels and `k` are all binary. This matches
  `Problem.size`, which counts binary lengths.
* **Canonical order by encoded word.** The facts are sorted by their encoded words rather than
  by a lexicographic order on `ℕ × ℕ × ℕ`. Mathlib's default order on `ℕ × ℕ × ℕ` is the
  product order, which is not total, while `List Bool` has a decidable linear order. Any fixed
  canonical order would do. A polynomial-time machine can convert between any two such orders
  by sorting.
* **Labels outside the alphabet.** The encoding treats every label `a : ℕ` the same way.
  Whether a label is a letter of `Σ = Fin n` is part of `Problem.IsYes` (Problem.NOTES.md,
  choice 4), not of the encoding.
* **No bound on `k`.** Values of `k` larger than `|D|` are allowed and encoded as given.
* **The language is not encoded.** `L` and its gadget are part of the fixed parameter `q`, so
  they do not appear in the instance encoding (data complexity). Hardness is required for each
  `q` separately, with the same encoding `enc` for all of them.
