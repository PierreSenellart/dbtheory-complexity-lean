# Notes on Problem.lean

Formalized result: Theorem 6.1 of the published paper (Theorem 4 of the full
version): "For every odd integer k ≥ 1, the problem k-Counterfactual
Explanation(ℝ, D₁) is NP-complete even when |S⁺| = |S⁻| = (k + 1)/2".
Problem.lean defines one decision problem for each odd `k`: k-Counterfactual
Explanation(ℝ, D₁), restricted to inputs with |S⁺| = |S⁻| = (k + 1)/2.

## Definitions and their sources in the paper

| Lean | Paper |
|---|---|
| `l1Dist` | the metric `d_n` of the family `D₁` (§2, "Continuous case", with `p = 1`): the ℓ₁-norm distance on ℝⁿ, `∑ᵢ |uᵢ - vᵢ|`. |
| `knnPositive k S⁺ S⁻ x` | `f^k_{S⁺,S⁻}(x̄) = 1` (§2, "Nearest neighbor classification"): there is `T ⊆ S⁺ ∪ S⁻` with `|T| = k`, the majority of the points of `T` belong to `S⁺` (written `k < 2·|T ∩ S⁺|`), and `d(x̄,ȳ) ≤ d(x̄,z̄)` for all `ȳ ∈ T`, `z̄ ∈ (S⁺ ∪ S⁻) \ T` (optimistic tie-breaking). `f = 0` is the negation. |
| `IsCounterfactual` | counterfactual explanation (§3.1): `ȳ` with `f^k_{S⁺,S⁻}(x̄) ≠ f^k_{S⁺,S⁻}(ȳ)`. |
| `Param` | the fixed odd integer `k ≥ 1` (as a subtype `{k : ℕ // Odd k}`; an odd natural number is automatically ≥ 1). |
| `Instance` | the INPUT of k-Counterfactual Explanation(M, D) (§3.1): two sets `S⁺, S⁻ ⊆ ℝⁿ`, a vector `x̄ ∈ ℝⁿ`, a rational `ℓ > 0`. |
| `WellFormed` | the side conditions on the input: dimension `n > 0` (§2, `n > 0`), all vectors in `ℝⁿ`, `S⁺`, `S⁻` are sets, `|S⁺| = |S⁻| = (k+1)/2` (the restriction of Theorem 6.1), `|S⁺ ∪ S⁻| ≥ k` (the standing assumption of §2), `ℓ > 0`. |
| `IsYes` | the OUTPUT of k-Counterfactual Explanation(ℝ, D₁): yes iff there is a counterfactual explanation `ȳ ∈ ℝⁿ` for `x̄` with `d₁(x̄, ȳ) ≤ ℓ`, conjoined with `WellFormed`. |
| `size` | standard binary encoding length of the input. |

## Modeling choices

- **Rational entries.** The paper states the problem over `ℝⁿ` but does not say
  how real vectors are given as input; for a decision problem in NP the entries
  must be finitely represented, and the paper's reductions only produce rational
  data. We take all coordinates of `S⁺`, `S⁻` and `x̄` to be rationals (Lean `ℚ`),
  and `ℓ` is rational as the paper states. The counterfactual `ȳ` ranges over all
  of `ℝⁿ` (not only rational vectors), and all distances are computed in `ℝ`,
  exactly as in the paper.
- **Encoding of vectors and dimension.** A vector is a list of rationals. The
  dimension `n` is not a separate field: it is the length of `x̄`. Vectors of
  `S⁺`/`S⁻` whose length differs from `n` make the input ill-formed. `toVec`
  turns a list of length `n` into the corresponding element of `ℝⁿ`
  (`Fin n → ℝ`).
- **Encoding of sets.** `S⁺` and `S⁻` are given as lists of vectors; a list
  encodes a set only if it has no repetitions (`List.Nodup`), so that its length
  is the cardinality of the set. The restriction `|S⁺| = |S⁻| = (k + 1)/2` is
  stated as list lengths. The paper does not require `S⁺` and `S⁻` to be
  disjoint, so this is not required; the classifier is defined on the sets
  `S⁺ ∪ S⁻` and `T ∩ S⁺` exactly as in the paper's definition.
- **Conditions placed in `IsYes`.** `Instance` carries data only. All
  restrictions on inputs — `n > 0`, all vectors of dimension `n`, no repetitions
  in the lists for `S⁺` and `S⁻`, `|S⁺| = |S⁻| = (k+1)/2`, `|S⁺ ∪ S⁻| ≥ k`, and
  `ℓ > 0` — are collected in `WellFormed`, which is part of `IsYes`. An input that
  violates any of them is a no-instance.
- **Standing assumption `|S⁺ ∪ S⁻| ≥ k`.** §2 assumes it for every k-NN
  classifier. When `S⁺` and `S⁻` are disjoint it follows from
  `|S⁺| = |S⁻| = (k+1)/2`; we state it explicitly because the paper does not
  require disjointness.
- **Parameter.** `Param` is `{k : ℕ // Odd k}`, matching "for every odd integer
  `k ≥ 1`" (the paper only defines the classifier for odd `k`).
- **Size.** An integer `z` costs `Nat.size |z| + 1` bits (binary length plus a
  sign bit); a rational costs the sizes of its numerator and denominator in
  lowest terms. Each list element costs one extra unit and each list one more,
  for separators. `size` is the sum over `S⁺`, `S⁻`, `x̄` and `ℓ`. The dimension
  `n` is implicitly encoded by the vectors themselves; `k` is fixed and not part
  of the size.
- **Use of `ℚ` in `Instance`.** Lean's `ℚ` is a structure storing a numerator,
  a denominator and normalization invariants; it is a finite, concrete encoding
  of a rational number, not a real number.
