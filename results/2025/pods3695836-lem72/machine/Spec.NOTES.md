# Notes on `Spec.lean` (Lemma 7.2)

`Spec.lean` defines an encoding `Spec.enc : Problem.Instance ↪ List Bool` and proves that its length
and `Problem.size` are polynomially related in both directions (`Spec.enc_length_le` and
`Spec.size_le_enc`). It then states Lemma 7.2 as `MainStatement`: for every aggregate operator
`q : Problem.Param` with a descending chain, the set `{i | Problem.IsYes q i}` is `NL`-hard under
logspace many-one reductions (`Cslib.Complexity.LogSpaceHard @Cslib.Complexity.NL Spec.enc`),
with instances encoded by `Spec.enc`. `MainStatement` is stated but not proved, and nothing assumes
it.

## The encoding

All building blocks come from the library (`Turing.MultiTapeTM`):

* `encNat n = n.bits`: binary, least significant bit first, with no leading zeros. `0` is the
  empty word.
* `frame w`: each bit `b` of `w` becomes `[true, b]`, followed by a final `false`. The frame is
  self-delimiting and has length `2 |w| + 1`.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* `encList e [a₁, …, aₙ] = frame (e a₁) ++ … ++ frame (e aₙ)`.
* `encBits w = w`.

The encoding is built from them as follows:

| Object | Encoding |
|---|---|
| Pair `(a, b) : ℕ × ℕ` (an `S₁`/`S₂` fact, or an element `(n, d)` of the target multiset) | `Spec.encPairNat = encPair encNat encNat` |
| Quadruple `(a, b, n, d)` (the `R`-fact `R(a, b, n/d)`) | `Spec.encQuad = encPair encNat (encPair encNat (encPair encNat encNat))` |
| Finite set `s` | `Spec.encFinset e s = encList encBits (sort (s.map e))`: the codes of the elements, sorted in increasing lexicographic order of `List Bool` (Mathlib's `LinearOrder (List Bool)`, with `false < true`; a proper prefix comes first), each one framed |
| Target list `I.target` | `encList encPairNat I.target`, in the order of the list |
| Instance `I` | `Spec.encTuple (I.R, I.S1, I.S2, I.target)`, where `encTuple = encPair (encFinset encQuad) (encPair (encFinset encPairNat) (encPair (encFinset encPairNat) (encList encPairNat)))` |

`Spec.toTuple` is the injective map from an instance to the tuple of its four fields.
`Spec.enc = toTuple.trans encTuple`.

## Choices

1. **Library encodings.** Following the library's advice in `manual/workflows/choosing-models.md`,
   I reused `encNat`, `encPair`, `encList` and `encBits` instead of defining new representations.
   Natural numbers are in binary, as `Problem.size` measures them.
2. **Finite sets.** `Finset` has no canonical order. To make the code a function of the set and
   to keep it injective, the elements are listed in increasing order of their own codes, with
   the lexicographic order of `List Bool`. Each element appears once because a `Finset` has no
   duplicates. `Finset.sort` is computable, and so is the order on `List Bool`, so `enc` is a
   compiled definition. Injectivity: the sorted list determines the set of codes
   (`Finset.sort_toFinset`), and `Finset.map` along an embedding is injective.
3. **Target multiset.** `Problem.Instance.target` is a `List`, not a multiset. It is encoded as
   that list, in the given order. Two lists that are permutations of each other are therefore
   different instances with different codes, although they denote the same multiset `X`. This
   follows `Problem.lean`, which fixes the instance type.
4. **Rational numbers.** A number is the `(numerator, denominator)` pair of naturals given in the
   instance. The encoding does not reduce fractions, and it does not reject zero denominators.
   Those instances have a code like every other instance, and `Problem.IsYes` rejects them
   (`WellFormed`).
5. **Field order.** The fields are encoded in their declaration order: `R`, `S1`, `S2`, `target`.
   All of them except the last are framed.
6. **Size bounds.** `Problem.size` counts `1` per fact or target element, plus
   `bits n = max 1 (Nat.size n)` per number. The code of a number has length `Nat.size n`, and
   `Nat.size n ≤ bits n ≤ Nat.size n + 1`. Framing at most doubles a length and adds one. So
   every element costs at most a constant times its contribution to `size`, and the reverse also
   holds. The proved bounds are linear (exponent `d = 1`):
   * `(enc i).length ≤ 14 * (size i + 1)`;
   * `size i ≤ 5 * ((enc i).length + 1)`.
7. **Statement.** `MainStatement` is exactly the required definition. It quantifies over every
   `q : Problem.Param`, that is, over every aggregate operator with a descending chain. Hardness is
   `Cslib.Complexity.LogSpaceHard` for the class `Cslib.Complexity.NL`: every problem in `NL`,
   under any encoding of its instances, reduces to `{i | Problem.IsYes q i}` by a function
   computable in logarithmic space with respect to `Spec.enc`.

## Auxiliary declarations in `Spec`

`encFinset`, `encPairNat`, `encQuad`, `toTuple` and `encTuple` define the encoding. The lemmas
`length_encFinset`, `length_encNat`, `length_encQuad`, `length_encPairNat`, `length_enc`,
`size_le_bits`, `bits_le_size`, `list_sum_le_mul` and `finset_sum_le_mul` give the exact length of
the code and the arithmetic behind the two size bounds.
