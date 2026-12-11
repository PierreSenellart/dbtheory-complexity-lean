# Notes on Spec.lean (Theorem 7.9)

## The statement

`MainStatement` says: for every value `q : Problem.Param` (the constants `c₁`, `c₂`),
the set of yes-instances `{i | Problem.IsYes q i}` is NP-hard under polynomial-time many-one
reductions (`Cslib.Complexity.NPHard`). The instances are encoded by `Spec.enc`. The parameter `q`
is fixed before the input and is not part of the encoding. Each constant pair `q` gives its own
problem, and the claim is made for all of them, including `c₁ = c₂`, since the paper says the
constants are "not necessarily distinct".

## The encoding `Spec.enc`

Every building block comes from the library
(`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`), as its manual recommends
(reuse `encNat`, `encPair`, `encList` and so on):

| Object | Encoding |
|---|---|
| Natural number `n` (all non-numeric constants of `S₁`, `S₂` and the first two columns of `T`) | `encNat`: binary, least significant bit first (`n.bits`). It has `Nat.size n` bits, and `0` is the empty word. |
| Integer `z` (the numeric column of `T` and the bound) | `encIntBin`: a sign bit, then the binary magnitude. It has `Nat.size z.natAbs + 1` bits. |
| Fact `S₁(a, b)` or `S₂(a, b)` | `encSFact = encPair encNat encNat`, i.e. `frame (bits a) ++ bits b`. |
| Fact `T(a, b, v)` | `encTFact = encPair encNat (encPair encNat encIntBin)`. |
| Finite set of facts `s` | `encFinset e s`: the codes `e x` of the facts are sorted in the lexicographic order of `List Bool` (Mathlib's `LinearOrder (List Bool)`, with `false < true`). The sorted list is then encoded with `encList encBits`, which concatenates the framed codes. |
| Instance `⟨⟨s₁, s₂, t⟩, bound⟩` | `encPair (encFinset encSFact) (encPair (encFinset encSFact) (encPair (encFinset encTFact) encIntBin))` applied to `(s₁, s₂, t, bound)`. |

`frame w` doubles every bit of `w` (each bit `b` becomes `true, b`) and appends the terminator
`false`. This makes every framed component self-delimiting.

### Choices

1. **Binary numbers.** All numbers are in binary, which matches `Problem.size` (it charges each
   number its binary length). Binary is the standard choice and the one the size measure fixes.
2. **Canonical form for finite sets.** A `Finset` has no order, so a computable encoding must
   choose one. The code of a set is the sorted list of its elements' codes. Sorting the codes
   themselves, rather than the facts, gives one generic definition for all three relations and
   needs only the injectivity of the element encoding. The order is fixed, so the code depends
   only on the set. Injectivity follows from `Finset.sort_toFinset` and the injectivity of
   `Finset.map`. A set with no facts is the empty list, so its code is the empty word.
3. **Field order.** The tuple order is `S₁`, `S₂`, `T`, then the bound, following the field order
   of `Problem.Instance`/`Problem.DB`. All components except the last (the bound) are framed by
   `encPair`.
4. **Fixed part not encoded.** `c₁` and `c₂` belong to the query (the `Param`), not to the input.
   They are neither encoded nor measured, consistent with `Problem.size`.
5. **Computability.** `enc` is a plain computable definition. `Finset.sort` is merge sort on the
   underlying multiset, and the order on `List Bool` is decidable. `#eval` of `Spec.enc` on a
   sample instance gives the same bits regardless of the order in which the elements of the
   `Finset` literals are written.

## Size bounds

* `Spec.length_enc` computes the length exactly. A set contributes
  `∑ x ∈ s, (2 * |e x| + 1)`, and each `encPair` contributes `2 * |first| + 1 + |second|`.
* `Spec.enc_length_le` uses `c = 50`, `d = 1`: `|enc i| ≤ 50 * (size i + 1)`. Each fact costs at
  most 7 times its `size` contribution, because `natBits ≥ 1` absorbs the framing bits. The
  outer framing at most doubles the length.
* `Spec.size_le_enc` uses `c = 2`, `d = 1`: `size i ≤ 2 * (|enc i| + 1)`. This uses
  `natBits n ≤ Nat.size n + 1`; the extra `+1` is paid by the framing terminator of each
  framed component.

So the encoding length and `Problem.size` are linearly related in both directions.

All declarations are proved in full. They depend only on `propext`, `Classical.choice` and
`Quot.sound`. `MainStatement` is stated, not proved.
