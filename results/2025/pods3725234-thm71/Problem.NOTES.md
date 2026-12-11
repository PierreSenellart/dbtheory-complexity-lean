# Notes on Problem.lean

Formalized result: Theorem 7.1 of the published paper (Theorem 6 in the full
version), "The problem k-Counterfactual Explanation({0, 1}, D_H) is NP-complete
for every fixed odd integer k ≥ 1". There is one decision problem per fixed odd
`k`.

## Correspondence with the paper

- `Param` — the fixed odd integer `k ≥ 1` (Section 2, "Nearest neighbor
  classification", and the problem statement in Section 3: "Fix an odd integer
  k ⩾ 1"). It is modeled as `{k : ℕ // Odd k}`; for a natural number, oddness
  already gives `k ≥ 1`.
- `Instance` — the input of `k-Counterfactual Explanation(M, D)` (Section 3.1)
  with `M = {0,1}`: two sets `S⁺, S⁻ ⊆ {0,1}^n`, a vector `x̄ ∈ {0,1}^n`, and a
  rational `ℓ > 0`.
- `hamming` — the Hamming distance `d_n` of the discrete case `D_H` (Section 2,
  "Metric spaces studied in the paper"): the number of components `i` with
  `x̄[i] ≠ ȳ[i]`.
- `classifiesPositive k S⁺ S⁻ x̄` — `f^k_{S⁺,S⁻}(x̄) = 1`, the "optimistic" k-NN
  classifier of Section 2: there is `T ⊆ S⁺ ∪ S⁻` with `|T| = k`, the majority of
  the points of `T` belong to `S⁺`, and `d_n(x̄,ȳ) ≤ d_n(x̄,z̄)` for all `ȳ ∈ T`,
  `z̄ ∈ (S⁺ ∪ S⁻) \ T`. Otherwise `f^k_{S⁺,S⁻}(x̄) = 0`.
- `WellFormed` — the conditions the paper imposes on the input (see below).
- `IsYes k I` — the OUTPUT of `k-Counterfactual Explanation({0,1}, D_H)`: there
  is a counterfactual explanation `ȳ ∈ {0,1}^n` for `x̄` (i.e.
  `f^k(x̄) ≠ f^k(ȳ)`) with `d_n(x̄, ȳ) ≤ ℓ`; conjoined with `WellFormed`.
- `size` — standard encoding size of the input (see below).

## Modeling choices

1. **Vectors.** A vector of `{0,1}^n` is a `List Bool` of length `n`
   (`true` = 1, `false` = 0). The dimension `n` is not a separate field: it is
   the length of `x̄`.
2. **Sets.** `S⁺` and `S⁻` are `Finset (List Bool)`, i.e. genuine sets (no
   multiplicities), as in the paper.
3. **Rational `ℓ`.** Given as a pair of natural numbers `ellNum / ellDen`
   (since `ℓ > 0`, no sign is needed). The condition `d_n(x̄,ȳ) ≤ ℓ` is
   written `d_n(x̄,ȳ) · ellDen ≤ ellNum`, which is equivalent when
   `ellDen > 0`. The fraction need not be in lowest terms.
4. **Input conditions moved into `IsYes`** (an input violating any of them is a
   no-instance), collected in `WellFormed`:
   - `n > 0` (the paper considers `M^n` for `n > 0`), i.e. `x̄` is non-empty;
   - every vector of `S⁺ ∪ S⁻` has length `n` (the sets are subsets of `{0,1}^n`);
   - `|S⁺ ∪ S⁻| ≥ k`, the paper's standing assumption in the definition of
     the k-NN classifier ("We assume that |S⁺ ∪ S⁻| ⩾ k");
   - `ellDen > 0` (well-defined rational) and `ellNum > 0` (`ℓ > 0`).
5. **"Majority of points of T belong to S⁺".** Formalized as
   `2 · |{t ∈ T | t ∈ S⁺}| > k` (= `|T|`). The paper does not say whether `S⁺`
   and `S⁻` may intersect; they are not required to be disjoint here, and a
   point lying in both counts as a point of `S⁺` in this majority test, which is
   the literal reading of "belong to `S⁺`".
6. **Counterfactual condition.** `f^k(x̄) ≠ f^k(ȳ)` with `f^k` valued in
   `{0,1}` is stated as `¬ (f^k(x̄) = 1 ↔ f^k(ȳ) = 1)`.
7. **The candidate `ȳ`** ranges over all lists of booleans of length `n`
   (all of `{0,1}^n`), not only over the training examples.
8. **Size.** Each vector costs its length (one bit per component) plus one
   (separator); `ℓ` costs the binary lengths (`Nat.size`) of its numerator and
   denominator, plus one each. This is linear in the usual encoding size of
   `(S⁺, S⁻, x̄, ℓ)`. `k` is not counted (it is fixed).
