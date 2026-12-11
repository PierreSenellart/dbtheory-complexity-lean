# Notes on `Problem.lean`

The formalized family is **k-Minimal Sufficient Reason({0,1}, D_H)** from Barceló et al.,
"Explaining k-Nearest Neighbors: Abductive and Counterfactual Explanations" (PODS 2025).
Theorem 7.4 of the published paper (Theorem 7 and Corollary 5 of the full version) is about
this problem for every odd integer k ≥ 3. There is one decision problem for each such k.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param` = `{k : ℕ // Odd k ∧ 3 ≤ k}` | The fixed odd integer k ≥ 3 of Theorem 7.4 ("for every odd integer k ≥ 3"). |
| `Instance` (`pos`, `neg`, `x`, `X`) | INPUT of *k-Minimal Sufficient Reason(M, D)* (Section 3.1), with M = {0,1}: two sets S⁺, S⁻ ⊆ Mⁿ, a vector x̄ ∈ Mⁿ, and X ⊆ {1,…,n}. |
| `size` | The usual encoding size of such an input (see below). |
| `hamming` | The Hamming distance d_n on {0,1}ⁿ, i.e. the family D_H (Section 2, "Discrete case"). |
| `classifiesPositive k S⁺ S⁻ z` | f^k_{S⁺,S⁻}(z) = 1 (Section 2, "Nearest neighbor classification"): there is T ⊆ S⁺ ∪ S⁻ with \|T\| = k, the majority of points of T in S⁺, and d_n(z,y) ≤ d_n(z,w) for all y ∈ T, w ∈ (S⁺ ∪ S⁻) \ T. When this does not hold, f^k_{S⁺,S⁻}(z) = 0. |
| `IsSufficientReason` | "X is a sufficient reason for x̄ with respect to f^k_{S⁺,S⁻}" (Section 3.1): f(x̄) = f(ȳ) for every ȳ ∈ Mⁿ with x̄[i] = ȳ[i] for each i ∈ X. |
| `IsMinimalSufficientReason` | "X is minimal" (Section 3.1): X is a sufficient reason and there is no sufficient reason Y with Y ⊊ X. |
| `WellFormed` | The restrictions the paper places on the input (see below). |
| `IsYes` | OUTPUT "Yes, if X is a minimal sufficient reason for x̄ w.r.t. f^k_{S⁺,S⁻}", for well-formed inputs. |

## Modeling choices

1. **Vectors.** A vector of {0,1}ⁿ is a `List Bool` of length n, with `true` = 1 and
   `false` = 0. The dimension n is not stored separately. It is the length of `x`.
2. **Component indices.** The paper numbers components 1,…,n. Here they are numbered
   0,…,n−1, i.e. paper component i is list position i−1. So `X : Finset ℕ` must be a subset
   of `Finset.range n`. This only renames the components.
3. **Sets S⁺, S⁻ and X** are stored as `Finset`s, since the paper calls them sets. The paper
   does not require S⁺ and S⁻ to be disjoint, so they are not required to be. The
   classification follows the paper's definition literally: T ranges over subsets of the set
   S⁺ ∪ S⁻, and "the majority of points of T belong to S⁺" is `k < 2·|T ∩ S⁺|` (since |T| = k).
4. **Input conditions are placed in `IsYes`** (through `WellFormed`), not in the `Instance`
   type. An input that violates any of them is a no-instance. The conditions are:
   - n > 0 (Section 2 considers Mⁿ for n > 0): `0 < x.length`;
   - S⁺, S⁻ ⊆ Mⁿ: every vector in `pos` and `neg` has length n;
   - X ⊆ {1,…,n} (here `{0,…,n−1}`);
   - |S⁺ ∪ S⁻| ≥ k (Section 2: "We assume that |S⁺ ∪ S⁻| ⩾ k").
   x̄ ∈ Mⁿ holds by definition, since n is the length of x̄.
5. **The universal quantification over ȳ ∈ Mⁿ** in the definition of a sufficient reason
   ranges over lists `y` with `y.length = x.length`. "x̄[i] = ȳ[i] for each i ∈ X" is
   `y[i]? = x[i]?` for each `i ∈ X`. Because the lengths are equal and X ⊆ {0,…,n−1} in a
   well-formed input, this matches the paper's condition.
6. **Equality of classifications** f(x̄) = f(ȳ) is stated as
   `classifiesPositive … y ↔ classifiesPositive … x`, since f takes the values 0 and 1 only.
7. **Hamming distance** is computed on two lists as the number of positions where
   `zipWith` finds different entries. This is the Hamming distance when the lengths are
   equal, and every distance used in a well-formed instance is between vectors of length n.
8. **Size.** Each vector of S⁺, S⁻ and x̄ costs its length n plus 1 (one bit per component
   plus a separator). Each element i of X costs the binary length of i (`Nat.size i`) plus 1.
   One more unit is added for the whole instance. So the size is Θ(n·(|S⁺| + |S⁻| + 1) +
   Σ_{i∈X} log i), which is the standard size of such an input. k is not measured, because it
   is the fixed parameter.
9. **Decision problem.** The paper defines k-Minimal Sufficient Reason directly as a decision
   problem (Section 3.1), and that is the problem formalized here. No optimization or search
   version is involved.
