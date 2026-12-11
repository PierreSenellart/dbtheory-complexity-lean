# Notes on `Spec.lean`

`Spec.lean` states Theorem 7.4 of Barceló, Kozachinskiy, Romero, Subercaseaux,
Verschae (PODS 2025) for `k-Check Sufficient Reason({0,1}, D_H)`. The statement is
coNP-hardness, matching the full version's Theorem 7 ("coNP-complete"), of which this
is the hardness half:

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.coNPHard Spec.enc {i | Problem.IsYes q i}
```

`Cslib.Complexity.coNPHard encB B` (cslib-frontier,
`CslibFrontier/Computability/Complexity/Reduction.lean`) means that every problem in
`coNP` (for any type of instances and any encoding of them) reduces to `B` under
polynomial-time many-one reductions. Polynomial time is measured on multitape Turing
machines over the bit-string encodings. The fixed part `q : Problem.Param` (the odd
`k ≥ 3`) is quantified outside the hardness claim, so the reduction may depend on `k`.
The encoding `Spec.enc` does not depend on `k`, and `k` is not part of the encoded
instance.

## The encoding `Spec.enc`

An instance `I = (S⁺, S⁻, x̄, X)` (`Problem.Instance`) is first mapped by
`Spec.toTuple` to the tuple of lists

```
(vecList S⁺, vecList S⁻, x̄, idxList X) : List (List Bool) × List (List Bool) × List Bool × List ℕ
```

and this tuple is then encoded by

```
Spec.encTuple = encPair (encList encBits) (encPair (encList encBits) (encPair encBits (encList encNat)))
```

The bit-string primitives all come from the library (`Turing.MultiTapeTM`), following the
manual's advice to reuse `encBits`, `encNat`, `encPair` and `encList`:

- **Vectors** (`List Bool`, the elements of `{0,1}ⁿ`) are encoded by `encBits`, which is
  the list itself (`false` = 0, `true` = 1). This is used for `x̄` and for each element
  of `S⁺` and `S⁻`.
- **Indices** of `X` (natural numbers, numbered from 1 as in `Problem.lean`) are encoded
  by `encNat`, binary with the least significant bit first (`Nat.bits`). The index is
  stored as it is, with no shift. Its length is `Nat.size i`, the same as the cost that
  `Problem.size` assigns to it.
- **Lists of items** are encoded by `encList e`: the concatenation of the framed encodings
  `frame (e a)` of the items. Framing doubles each bit and adds a terminator, so a framed
  word of length `m` has length `2m + 1`.
- **Tuples** are encoded by `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`. The four
  components are nested to the right, and only the last component (the list of indices)
  is unframed.

### Canonical order for finite sets

`S⁺`, `S⁻` (`Finset (List Bool)`) and `X` (`Finset ℕ`) are unordered. Each is converted to
a list with `Finset.sort`:

- `Spec.vecList s = s.sort (· ≤ ·)` sorts vectors in increasing order under Mathlib's
  lexicographic `LinearOrder (List Bool)`, with `false < true` and a proper prefix before
  its extensions.
- `Spec.idxList s = s.sort (· ≤ ·)` sorts indices in increasing numeric order.

The sorted list of a finite set is determined by the set, and it contains no duplicates.
`Finset.sort_toFinset` recovers the set from the list, which proves `toTuple` injective
(`Spec.toTuple_injective`). `encTuple` is an embedding by construction, so `Spec.enc`,
the composite `⟨toTuple, toTuple_injective⟩.trans encTuple`, is an embedding
`Problem.Instance ↪ List Bool`. `Finset.sort` is computable, so `Spec.enc` is a
computable definition, and it can be evaluated with `#eval`.

### What is (not) required of the encoded data

The encoding accepts every value of `Problem.Instance`, including ill-formed ones, such as
vectors of different lengths, `0 ∈ X`, indices larger than `n`, `n = 0` or fewer than `k`
points. `Problem.IsYes` classifies those as no-instances through `WellFormed`. The
dimension `n` is not stored separately. It is the length of `x̄`, as in `Problem.lean`.
The parameter `k` is not encoded, because it is the fixed part of the problem.

## Length bounds

`Spec.length_enc` gives the exact length:

```
|enc I| = 2·Σ_{v∈S⁺}(2|v|+1) + 1 + 2·Σ_{v∈S⁻}(2|v|+1) + 1 + 2|x̄| + 1 + Σ_{i∈X}(2·size i + 1)
```

Compare this with
`Problem.size I = Σ_{v∈S⁺}(|v|+1) + Σ_{v∈S⁻}(|v|+1) + (|x̄|+1) + Σ_{i∈X}(size i + 1)`.
Each term of the encoding is at most four times the matching term of `size`, and each
term of `size` is at most the matching term of the encoding, plus one in total. The bounds
are therefore linear:

- `Spec.enc_length_le`: `|enc I| ≤ 4 · (size I + 1)` (constants `c = 4`, `d = 1`);
- `Spec.size_le_enc`: `size I ≤ 1 · (|enc I| + 1)` (constants `c = 1`, `d = 1`).

Both are proved in full. `#print axioms` shows only `propext`, `Classical.choice` and
`Quot.sound`.

## Auxiliary declarations

`Spec.vecList`, `Spec.idxList`, `Spec.toTuple`, `Spec.toTuple_injective`, `Spec.encTuple`,
`Spec.sum_map_sort` (the sum over a sorted `Finset` equals the `Finset` sum) and
`Spec.length_enc` are helpers for the definition of `enc` and for the two bounds.
`MainStatement` is stated, but neither proved nor assumed.
