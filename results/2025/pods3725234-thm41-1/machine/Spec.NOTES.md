# Notes on `Spec.lean`

`Spec.lean` states Theorem 4.1, item 1 of the PODS 2025 paper (Theorem 1, item 2 of the full
version): *k-Minimum Sufficient Reason(ℝ, D_p) is NP-hard for every fixed odd integer k ≥ 1 and
integer p > 0*. It does so as

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes q i}
```

`q : Problem.Param` holds the fixed part (`k` odd and `p > 0`). For each such `q`, the set of
yes-instances must be NP-hard under the library's polynomial-time many-one reductions
(`Cslib.Complexity.PolyTimeReducible`, Turing-machine polynomial time), relative to the encoding
`Spec.enc`. `MainStatement` is neither proved nor assumed.

## The encoding `Spec.enc`

An instance `i = (pos, neg, x, ell)` is first turned into the nested tuple
`(pos, (neg, (x, ell)))` by `Spec.toTuple`, which is injective. The tuple is then encoded with
the library's standard embeddings from `Turing.MultiTapeTM`:

| Component | Type | Embedding |
|---|---|---|
| rational coordinate | `ℚ` | `encRat`: the framed pair `(q.num, q.den)`. The numerator uses `encIntBin` (a sign bit, then the binary digits of `|num|`, least significant first) and the denominator uses `encNat` (binary, least significant first). |
| vector (`x`, or an element of `pos`/`neg`) | `List ℚ` | `Spec.encVec = encList encRat`: each coordinate is framed and the results are concatenated. |
| set of vectors (`pos`, `neg`) | `List (List ℚ)` | `Spec.encVecs = encList encVec`. |
| size bound `ℓ` | `ℕ` | `encNat` (binary). |
| the whole tuple | nested pairs | `Spec.encTuple = encPair encVecs (encPair encVecs (encPair encVec encNat))`. The first component of each pair is framed and the second is appended. |

`frame w` writes each bit `b` of `w` as `true, b` and ends with `false`. A framed word therefore
has length `2|w| + 1` and can be parsed unambiguously, which is why every composite embedding
is injective. `Spec.enc` is `encTuple ∘ toTuple`. It is a computable definition, and the check
script compiles it.

### Choices

1. **Library embeddings reused.** `encRat`, `encIntBin`, `encNat`, `encList` and `encPair` are
   the encodings the library's manual recommends (“Reuse … before defining another
   representation”). Their computability and polynomial-time APIs are therefore available for
   any later reduction into this problem.
2. **Rationals as reduced `(num, den)` in binary.** Lean's `ℚ` is always in lowest terms with
   `den > 0`, so the encoding is canonical. Numbers are written in binary, never in unary. This
   matches `Problem.ratSize`, which counts bit lengths.
3. **`ℓ` in binary**, as `Problem.size` counts it (`ell.size`). The paper does not give `ℓ` in
   unary.
4. **Lists, not sets.** `pos` and `neg` are encoded as the lists stored in the instance. Order
   and repetitions are kept, so distinct `Problem.Instance` values have distinct codes, as
   `↪` requires. The problem itself only looks at `toFinset` (see Problem.NOTES.md).
5. **No dimension field.** The dimension `n` is the length of `x`. It is not encoded separately,
   in the same way that `Problem.Instance` does not store it.
6. **Fixed part not encoded.** `k` and `p` are part of `q`, not of the instance. They do not
   appear in the encoding. This matches the paper's “for every fixed k and p”.
7. **Ill-formed instances are encoded too.** Every `Problem.Instance` has a code, including
   instances with vectors of the wrong length or `ℓ = 0`. `Problem.IsYes` classifies such
   instances as no-instances.

## Size bounds

`Problem.size` and the encoded length are linearly related. Both bounds are proved in full:

* `Spec.enc_length_le` holds with `c = 28`, `d = 1`. A coordinate costs
  `(encRat q).length = 2·|num|.size + den.size + 3 ≤ 3·ratSize q`. A vector costs
  `(encVec v).length + 1 ≤ 7·vecSize v`. A list of vectors costs
  `(encVecs l).length ≤ 14·Σ vecSize`. Pair framing at most doubles each component and adds
  one bit.
* `Spec.size_le_enc` holds with `c = 1`, `d = 1`. For each coordinate,
  `ratSize q ≤ (encRat q).length`. For each vector, `vecSize v ≤ (encVec v).length + 1`. For a
  list of vectors, `Σ vecSize ≤ (encVecs l).length`, because each element's frame contributes at
  least `|encVec v| + 1`. The binary code of `ℓ` has exactly `ell.size` bits.

Only the standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.
