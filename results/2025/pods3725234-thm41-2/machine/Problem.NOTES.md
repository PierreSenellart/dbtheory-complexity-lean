# Notes on `Problem.lean`

Source: Barceló, Kozachinskiy, Romero, Subercaseaux, Verschae, *Explaining k-Nearest
Neighbors: Abductive and Counterfactual Explanations* (PODS 2025). The result is Theorem 4.1,
item (2) in `paper.txt` (Theorem 1, item 1 in `full-version.txt`): *k-Minimum Sufficient
Reason({0,1}, D_H) is NP-hard, for every fixed odd integer k ≥ 1.*

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param := {k : ℕ // Odd k}` | the fixed odd integer `k ≥ 1` (Sections 2 and 3.1: "Fix an odd integer k ≥ 1"). Every odd natural number is at least 1. |
| `Instance` | INPUT of the problem *k-Minimum Sufficient Reason(M, D)* (Section 3.1) for `M = {0,1}`: two sets `S⁺, S⁻ ⊆ {0,1}^n`, a vector `x ∈ {0,1}^n`, and an integer `ℓ`. The dimension `n` is stored explicitly. |
| `size` | the textbook size of that input (see below). |
| `dist` | the Hamming distance `d_n` on `{0,1}^n` that defines `D_H` (Section 2, "Discrete case"). |
| `knnPos k S⁺ S⁻ z` | `f^k_{S⁺,S⁻}(z) = 1`, the optimistic k-NN classifier of Section 2: there is `T ⊆ S⁺ ∪ S⁻` with `|T| = k`, a majority of whose points belong to `S⁺`, with `d_n(z,y) ≤ d_n(z,w)` for all `y ∈ T` and `w ∈ (S⁺ ∪ S⁻) \ T`. When it fails, `f^k_{S⁺,S⁻}(z) = 0`. |
| `IsSufficientReason k S⁺ S⁻ x X` | "X is a sufficient reason for x with respect to f^k_{S⁺,S⁻}" (Section 3.1): `f(x) = f(y)` for every `y ∈ {0,1}^n` with `y[i] = x[i]` for all `i ∈ X`. |
| `IsYes k I` | OUTPUT of *k-Minimum Sufficient Reason({0,1}, D_H)*: Yes iff there is a sufficient reason `X` for `x` with `|X| ≤ ℓ`. It also includes the input requirements the paper states (see below). |

## Modeling choices

1. **Bits and vectors.** `{0,1}` is modelled by `Bool` (`false` = 0, `true` = 1). A vector of
   `{0,1}^n` is a function `Fin n → Bool`, which is a function on a finite type. Component `i`
   of the paper (`1 ≤ i ≤ n`) is index `i - 1 : Fin n`. A set of components `X ⊆ {1,…,n}` is a
   `Finset (Fin n)`.
2. **Sets of examples.** `S⁺` and `S⁻` are `Finset`s of vectors, as the paper calls them sets.
   The paper does not require them to be disjoint, so they are not required to be here. A
   point in both sets counts as a member of `S⁺` when the majority of `T` is computed, which
   is what "the majority of points of T belong to S⁺" says literally. "Majority" of the `k`
   points of `T` means strictly more than half: `k < 2·|T ∩ S⁺|`.
3. **Input requirements moved into `IsYes`.** `Instance` holds data only. These conditions
   from the paper are conjuncts of `IsYes`, so an input that violates any of them is a
   no-instance:
   - `n > 0` (Section 2: "subsets S⁺ and S⁻ of Mⁿ, for n > 0");
   - `|S⁺ ∪ S⁻| ≥ k` (Section 2: "We assume that |S⁺ ∪ S⁻| ≥ k");
   - `ℓ > 0` (problem definition: "an integer ℓ > 0"). Because `ℓ > 0` is required, `ℓ` is
     a natural number.

   The appendix (Section 9.1 of `paper.txt`) mentions the threshold value `ℓ = 0`, which is
   outside the stated input domain `ℓ > 0`. We follow the problem definition exactly as
   Section 3.1 states it in both versions, so `ℓ = 0` gives a no-instance.
4. **Classifier as a proposition.** `f^k_{S⁺,S⁻}` takes values in `{0,1}`. Here it is the
   predicate `knnPos` (`f = 1` iff `knnPos` holds). So the sufficient-reason condition
   `f(x) = f(y)` becomes `knnPos … y ↔ knnPos … x`.
5. **Size.** `size I = (binary length of n) + (|S⁺| + |S⁻| + 1)·n + (binary length of ℓ)`.
   This counts one bit for each component of each listed vector (the members of `S⁺` and
   `S⁻`, and `x`), plus the binary lengths (`Nat.size`) of the numbers `n` and `ℓ`. The
   paper gives no numbers in unary.
6. **Decision problem.** The paper defines the decision problem itself, so no decision version
   had to be chosen.
