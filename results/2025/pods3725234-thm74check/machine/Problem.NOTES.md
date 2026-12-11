# Notes on `Problem.lean`

Paper: Barceló, Kozachinskiy, Romero, Subercaseaux, Verschae, *Explaining
k-Nearest Neighbors: Abductive and Counterfactual Explanations* (PODS 2025).
Formalized family: `k-Check Sufficient Reason({0,1}, D_H)` (Section 3.1,
with the discrete metric space family of Section 2), one decision problem for
each fixed odd integer `k ≥ 3`, as in Theorem 7.4. Only the Check problem is
formalized, not `k-Minimal Sufficient Reason`.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param` = `{k : ℕ // Odd k ∧ 3 ≤ k}` | The fixed odd integer `k ≥ 3` of Theorem 7.4. |
| `Instance` (`pos`, `neg`, `x`, `X`) | The input of k-Check Sufficient Reason(M, D) (Section 3.1): two sets `S⁺, S⁻ ⊆ Mⁿ`, a vector `x̄ ∈ Mⁿ`, a set `X ⊆ {1,…,n}`, here with `M = {0,1}`. |
| `size` | Standard encoding length of that input (see below). |
| `hamming` | The Hamming distance `d_n` on `{0,1}ⁿ` (Section 2, "Discrete case", `D_H`). |
| `knnPos k S⁺ S⁻ z` | `f^k_{S⁺,S⁻}(z) = 1` (Section 2, "Nearest neighbor classification"): there is `T ⊆ S⁺ ∪ S⁻` with `|T| = k`, the majority of points of `T` in `S⁺`, and `d_n(z,y) ≤ d_n(z,w)` for all `y ∈ T`, `w ∈ (S⁺ ∪ S⁻) \ T`. Its negation is `f^k_{S⁺,S⁻}(z) = 0`. |
| `IsSufficientReason` | "X is a sufficient reason for x̄ with respect to f^k_{S⁺,S⁻}" (Section 3.1): `f(x̄) = f(ȳ)` for every `ȳ ∈ Mⁿ` with `x̄[i] = ȳ[i]` for all `i ∈ X`. Equality of the two Boolean outputs is expressed as `↔` of the two `knnPos` propositions. |
| `WellFormed` | The standing assumptions of the paper on the input (see below). |
| `IsYes k I` | Output "Yes" of k-Check Sufficient Reason({0,1}, D_H): `I` is well formed and `X` is a sufficient reason for `x̄`. |

## Modeling choices

- **Vectors.** A vector of `{0,1}ⁿ` is a `List Bool` of length `n`
  (`false` = 0, `true` = 1). The dimension `n` is not stored separately: it is
  the length of `x̄`. All vectors of `S⁺` and `S⁻` are required (in
  `WellFormed`) to have that same length.
- **Components numbered from 1.** As in the paper, `X ⊆ {1,…,n}`; component
  `i` of a vector is the list entry at index `i - 1`.
- **Sets as `Finset`s.** `S⁺`, `S⁻` are `Finset (List Bool)` and `X` is a
  `Finset ℕ`, matching the paper's "sets" (no multiplicities).
- **Conditions moved into `IsYes`** (inputs violating them are no-instances),
  gathered in `WellFormed`:
  - `n > 0` (the paper considers `S⁺, S⁻ ⊆ Mⁿ` "for `n > 0`");
  - every vector of `S⁺` and `S⁻` has dimension `n`, and `X ⊆ {1,…,n}`
    (the input specification);
  - `|S⁺ ∪ S⁻| ≥ k` (the paper: "We assume that |S⁺ ∪ S⁻| ⩾ k").
- **Overlap of S⁺ and S⁻.** The paper does not require `S⁺ ∩ S⁻ = ∅`; neither
  do we. Following the definition literally, `T` ranges over subsets of the set
  `S⁺ ∪ S⁻`, and "the majority of points of `T` belong to `S⁺`" is
  `2 · |{t ∈ T | t ∈ S⁺}| > k`.
- **Quantification over ȳ.** The vectors `ȳ` in the definition of sufficient
  reason range over all lists of booleans of length `n`, i.e. over `{0,1}ⁿ`.
- **Size.** Each vector of `S⁺`, `S⁻` and `x̄` counts one unit per bit, plus
  one unit per vector (as a separator); each index `i ∈ X` counts its binary
  length `Nat.size i` plus one. This is linear in the usual encoding
  length `(|S⁺| + |S⁻| + 1)·n + Σ_{i∈X} log i` of the input.
