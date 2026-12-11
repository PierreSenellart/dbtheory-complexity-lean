# Notes on `Problem.lean`

Formalized problem: **k-Minimum Sufficient Reason(ℝ, D_p)**. This is the family of
problems in Theorem 4.1, item (1) of the PODS 2025 paper "Explaining k-Nearest
Neighbors: Abductive and Counterfactual Explanations". In the full version it is
Theorem 1, item 2. The definitions come from Section 2 (metric space families,
k-NN classification) and Section 3.1 (sufficient reasons, the problem k-Minimum
Sufficient Reason).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param` (`k`, `p`, `Odd k`, `0 < p`) | The fixed odd integer `k ≥ 1` and the integer `p > 0` of Theorem 4.1(1). `Odd k` on a natural number already implies `k ≥ 1`. |
| `Instance` (`pos`, `neg`, `x`, `ell`) | INPUT of k-Minimum Sufficient Reason(M, D): two sets `S⁺, S⁻ ⊆ Mⁿ`, a vector `x̄ ∈ Mⁿ`, an integer `ℓ > 0`, with `M = ℝ`. |
| `size` | Standard binary encoding size of the input (see below). |
| `toVec` | Reads an input vector as an element of `ℝⁿ`. |
| `lpDist p n` | `d_n`, the distance based on the ℓ_p-norm on `ℝⁿ` (the family `D_p`, Section 2, "Continuous case"): `(∑ᵢ |yᵢ − zᵢ|^p)^(1/p)`. |
| `classifiesPositive k p n S⁺ S⁻ y` | `f^k_{S⁺,S⁻}(ȳ) = 1`, using the paper's optimistic definition: there is `T ⊆ S⁺ ∪ S⁻` with `|T| = k`, a majority of `T` in `S⁺` (written `k < 2·|T ∩ S⁺|`), and `d_n(ȳ,ā) ≤ d_n(ȳ,c̄)` for all `ā ∈ T`, `c̄ ∈ (S⁺ ∪ S⁻) \ T`. `f = 0` is the negation. |
| `IsSufficientReason` | "X is a sufficient reason for x̄ w.r.t. f^k_{S⁺,S⁻}": every `ȳ ∈ ℝⁿ` with `ȳ[i] = x̄[i]` for all `i ∈ X` satisfies `f(ȳ) = f(x̄)`. |
| `WellFormed` | The conditions the paper places on the input (see below). |
| `IsYes` | OUTPUT: Yes iff there is a sufficient reason `X ⊆ {1,…,n}` for `x̄` with `|X| ≤ ℓ`. |

## Modeling choices

1. **Real coordinates are given as rationals.** The paper takes `S⁺, S⁻ ⊆ ℝⁿ` and
   `x̄ ∈ ℝⁿ`, but an input has to be finite data. Each coordinate is therefore a
   rational number (`ℚ`, which is always kept in lowest terms). The
   semantics still uses real numbers: the vectors are embedded in `ℝⁿ`, and the
   quantifier over `ȳ` in the definition of a sufficient reason ranges over all
   of `ℝⁿ` (`Fin n → ℝ`), as in the paper.
2. **Finite sets are given as lists.** `S⁺` and `S⁻` are lists of vectors, and
   each vector is a list of coordinates. The semantics uses the sets
   `pos.toFinset` and `neg.toFinset`, so repeated entries do not matter. The
   paper does not say that `S⁺` and `S⁻` must be disjoint, so overlapping sets
   are allowed. In that case the paper's definition is applied literally: the
   majority condition counts the elements of `T` that lie in `S⁺`.
3. **Dimension.** `n` is the length of `x`. Indices `{1,…,n}` are written
   `Fin n` (0-based).
4. **Input conditions are placed in `IsYes`.** The paper requires `n > 0`,
   `S⁺, S⁻ ⊆ Mⁿ` (all vectors have dimension `n`), `|S⁺ ∪ S⁻| ≥ k` (Section 2,
   "We assume that |S⁺ ∪ S⁻| ≥ k"), and `ℓ > 0`. These are collected in
   `WellFormed`, which is a conjunct of `IsYes`. An input that breaks any of
   them is a no-instance. `toVec` pads with zeros past the end of a list, but
   this padding is never used for well-formed instances.
5. **`ℓ` is a natural number**, and `ℓ > 0` is checked in `WellFormed`. A
   sufficient reason is a `Finset (Fin n)` of cardinality at most `ℓ`.
6. **Distance.** `d_n` is written out explicitly as the ℓ_p-norm of the
   difference. It is the root of a sum of natural `p`-th powers of absolute
   values, and the root uses `Real.rpow` with exponent `1/p`.
7. **Size.** Each rational coordinate costs the bit length (`Nat.size`) of the
   absolute value of its numerator, plus the bit length of its denominator,
   plus 1 for the sign. Each vector costs the sum over its coordinates plus 1.
   The size of an instance is the sum of the sizes of all vectors in `S⁺`,
   `S⁻` and `x̄`, plus the bit length of `ℓ`, plus 1. `ℓ` is counted in
   binary, because the paper does not give it in unary.
8. **Fixed part.** `k` and `p` form `Param`. They are not part of the
   instance and are not counted in `size`. This matches the paper's "for every
   fixed odd integer k ≥ 1 and integer p > 0".
