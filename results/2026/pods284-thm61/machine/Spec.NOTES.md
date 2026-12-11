# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.1, item 2, of Standke and Kimelfeld, "Tractability Frontiers of
the Shapley Value for Aggregate Conjunctive Queries", in the setting of `cslib-frontier`:

```lean
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    Cslib.Complexity.SharpPMetricHard Spec.enc Turing.MultiTapeTM.encNat (Problem.count q)
```

For every case (a CQ without self-joins that is not sq-hierarchical), there is a value `q` of
the fixed part for that case, meaning a schema and a localized value function `τ` that can be
computed in polynomial time. For that `q`, the function `Problem.count q` is #P-hard under
metric (one-query) reductions. This function maps an instance `(Dⁿ, Dˣ, f)` to
`Shapley(f, Dup ∘ τ ∘ Q)[D] · |Dⁿ|!`. Its instances are encoded by `Spec.enc`, and its answers
are written in binary by `Turing.MultiTapeTM.encNat`, which the dictated statement fixes.
The transformation between `count` and the Shapley value is the one in `Problem.NOTES.md`:
multiply or divide by `|Dⁿ|!`.

See `REPORT.md` for a problem with this statement in the Boolean cases. That problem does not
depend on the encoding.

## The encoding `Spec.enc`

The encoding only writes the instance down. It does not compute anything about the instance
beyond a canonical order of the facts of a set.

**Two-bit symbols.** The bit string is a sequence of pairs of bits:

| symbol | meaning |
|---|---|
| `[true, b]` | the binary digit `b` |
| `[false, false]` | end of a natural number |
| `[false, true]` | end of a sequence |

**Components:**

- `encBits` writes a binary word: each digit as `[true, b]`, then `[false, false]`.
- `encN n` is `encBits n.bits`: the binary digits of `n`, least significant first, as in
  `Turing.MultiTapeTM.encNat`. Zero is the empty word.
- `encZ z` is the sign digit `[true, decide (z < 0)]` followed by `encN |z|`. This follows the
  sign/magnitude convention of `Problem.intSize` and of `Problem.tupleWord`.
- `encSeq e l` writes the codes of the elements of `l` one after the other, then `[false, true]`.
- `encFact R(a₁,…,aₖ)` is `encN R ++ encSeq encZ [a₁,…,aₖ]`.
- `encSet s`: a `Finset` has no order of its own, so its facts are written in a canonical
  order. The order is the lexicographic order on their codes `encFact` (Mathlib's
  `LinearOrder (List Bool)`, pulled back along the injective `encFact` in `Spec.factOrder`;
  `Finset.sort` sorts the facts). The sorted list is written with `encSeq encFact`.
- `encInst (Dⁿ, Dˣ, f)` is `encSet Dⁿ ++ encSet Dˣ ++ encFact f`, and `enc` is `encInst`
  together with its injectivity proof.

**Choices:**

- The **relation name**, a natural number, is written in the instance and not looked up in the
  schema. The schema is part of the fixed part `q`, but the encoding does not depend on `q`, as
  `MainStatement` requires. Facts that are not over the schema can be encoded, and `count`
  gives `0` on them.
- **`Dⁿ` and `Dˣ` are encoded separately**, so that which facts are endogenous is part of the
  input, as in the paper. The input may have overlapping sets or `f ∉ Dⁿ`, and the encoding
  writes it anyway. `Problem.count` gives `0` on such inputs.
- **Unique decodability.** Every code of a natural number, an integer, or a fact starts with
  `[true, _]` or `[false, false]`, never with `[false, true]`. So a sequence's end marker cannot
  be mistaken for the start of an element. `PrefixInj` (a code followed by anything determines
  both) is proved for every component. `Finset.sort_toFinset` recovers a set from its sorted
  list, which gives injectivity of `enc` (`encInst_injective`).
- **Computability.** `enc` is a plain computable definition. It uses no `implemented_by`,
  `extern`, or `partial`. Sorting uses `Finset.sort` with the decidable order on `List Bool`.

## Length bounds

`Problem.size` sums, over the facts of `Dⁿ`, `Dˣ` and `f`, the quantity
`(Nat.size R + 1) + Σ (Nat.size |aᵢ| + 1)`. With `Nat.size_eq_bits_len`:

- `|encN n| = 2·Nat.size n + 2`, and `|encZ z| = 2·intSize z + 2 ≤ 4·intSize z`.
- So `factSize g ≤ |encFact g| ≤ 6·factSize g`.
- `|enc i| = Σ_{Dⁿ} |encFact| + 2 + Σ_{Dˣ} |encFact| + 2 + |encFact f|`.

Hence:

- `enc_length_le` holds with `c = 6`, `d = 1`: `|enc i| ≤ 6·size i + 4 ≤ 6·(size i + 1)`.
- `size_le_enc` holds with `c = 1`, `d = 1`: `size i ≤ |enc i|`.

Both are proved in full in `Spec.lean`. `#print axioms` lists only `propext`,
`Classical.choice`, and `Quot.sound`.
