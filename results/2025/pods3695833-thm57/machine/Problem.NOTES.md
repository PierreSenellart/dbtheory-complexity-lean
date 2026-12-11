# Notes on `Problem.lean`

Paper: Arenas et al., *Towards Tractability of the Diversity of Query Answers:
Ultrametrics to the Rescue* (PODS 2024). The result is Theorem 5.7 of the published
version (Theorem 5.4 of the full version, proved in its Appendix C.3): "The
DiversityExplicit[δ] problem is NP-hard even for a monotone, efficiently computable
diversity function δ extending an ultrametric."

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `U` | The universe 𝒰 of possible solutions (Section 2, "Diversity setting"); the paper says 𝒰 is infinite and, in all its scenarios, countably infinite ("Complexity analysis of algorithms"). |
| `IsMetric` | Metric `d : 𝒰 × 𝒰 → ℚ≥0` (Section 2): `d(a,b)=0` iff `a=b`, symmetry, triangle inequality. |
| `IsUltrametric` | Ultrametric (Section 4, "Ultrametrics"): a metric with the strong triangle inequality `u(a,c) ≤ max{u(a,b),u(b,c)}`. |
| `IsDiversityFunction` | Diversity function δ extending a metric `d` (Section 2): `δ : finite(𝒰) → ℚ≥0`, `δ(S)=0` iff `|S|=1`, `δ({a,b}) = d(a,b)`, closed under isomorphism (every bijection `f : 𝒰 → 𝒰` preserving `d` satisfies `δ(S) = δ(f(S))`). |
| `IsMonotone` | Monotone diversity function (Definition 5.6). |
| `Param` | The fixed part: a diversity function δ together with the ultrametric `u` it extends, restricted (as in Theorem 5.7) to δ monotone and extending an ultrametric. |
| `Instance` | The input of DiversityExplicit[δ] (Section 2, "Diversity problems": a finite set `S ⊆ 𝒰` and `k > 1`) plus the threshold `th` of its decision variant. |
| `size` | Binary size of the instance. |
| `IsYes` | The decision variant of DiversityExplicit[δ] stated in Section 2 ("deciding if … a set `S' ⊆ S` with `δ(S') ≥ th` exists"), where `S'` ranges over subsets with `|S'| = k`, as in the output `arg max_{S' ⊆ S : |S'| = k} δ(S')`. |

## Modeling choices

1. **Universe.** The paper leaves 𝒰 abstract (an infinite set, countably infinite in
   all its scenarios). It is fixed to `ℕ`: an element of 𝒰 is a natural number, given
   in binary. Any other countable universe, such as tuples of constants, is taken to be
   encoded as natural numbers. Since `Param : Type` is required, 𝒰 cannot be a type
   field of `Param`.
2. **Values in `ℚ≥0`.** Distances and diversity values have type `ℚ≥0` (Mathlib's
   `NNRat`), matching the paper's codomain `ℚ≥0`.
3. **Domain of δ.** The paper's δ is defined on `finite(𝒰)`, the *non-empty* finite
   subsets. In Lean, δ is a function `Finset ℕ → ℚ≥0`. Its value on `∅` is unconstrained
   and never used: all the conditions in `IsDiversityFunction` are stated for non-empty
   sets, and in `IsYes` the chosen `S'` has `|S'| = k ≥ 2`. (The condition
   `δ({a,b}) = d(a,b)` is stated for all `a, b`. When `a = b` this is `δ({a}) = 0`,
   which the first condition already implies.)
4. **Monotonicity (Definition 5.6).** The listings `A = {a₁,…,a_ℓ}` and
   `A' = {a'₁,…,a'_ℓ}` are taken to be without repetition, so `|A| = |A'| = ℓ` and
   `aᵢ ↦ a'ᵢ` is a bijection. This is how the full version's proof reads the
   definition: it uses `h(aᵢ) = bᵢ` and `|A| = |B|`. In Lean, the listings are
   injective maps `Fin ℓ → ℕ`. The case `ℓ = 0` is trivially satisfied.
5. **"Efficiently computable" is not part of `Param`.** The theorem also asks δ to be
   efficiently computable. That is a computational-complexity property, and the task
   says to state nothing about complexity, so `Param` does not include it. `Param`
   covers all monotone diversity functions that extend an ultrametric. Any requirement
   that δ be efficiently computable has to be added wherever the result itself is
   stated. The ultrametric `u` is part of `Param` because δ "extends" it and the
   conditions on δ refer to it.
6. **Threshold.** The paper does not specify the threshold's domain or encoding. Since
   δ takes values in `ℚ≥0`, `th` is a non-negative rational, given as two naturals
   `thNum` and `thDen` (`th = thNum / thDen`). An instance with `thDen = 0` is not a
   well-formed rational, and `IsYes` treats it as a no-instance.
7. **Condition `k > 1`.** The paper's input requires `k > 1`. Following the task's
   convention, `Instance` has no proof field for this. Instead, `IsYes` requires
   `1 < k`, so an instance with `k ≤ 1` is a no-instance.
8. **Non-emptiness of `S`.** The paper takes `S ∈ finite(𝒰)` (non-empty). This is not
   imposed separately: any yes-instance has a subset `S' ⊆ S` with `|S'| = k ≥ 2`, so
   `S` is non-empty anyway.
9. **Size.** Each element of `S`, and each of `k`, `thNum` and `thDen`, counts as the
   length of its binary representation plus one (`Nat.size n + 1`), so that the number
   `0` and the separators are also counted. The paper never says that `k` is given in
   unary for DiversityExplicit[δ]; it says so only for the CQ setting of Corollary 5.5.
   So `k` is measured in binary.
10. **`S` as a `Finset`.** The input set `S` is a `Finset ℕ`, which is a finite set as
    in the paper. Its encoding size is the sum over its elements described in item 9.

## Correction by the experimenters (2026-11-20)

Item 5 above is superseded. The proof run passed with a
diversity function whose evaluation is as hard as 3-colorability, and reported that the
statement was thereby weaker than Theorem 5.7, which asks for an *efficiently computable*
δ. The condition can be stated with Mathlib's Turing machines, as the file of Theorem 6.3 of
the same paper does for its algorithms, and `Param` now has the field `δ_efficient`: a
multi-stack Turing machine computes δ on the word of a finite set in polynomial time
(`IsEfficientlyComputable`, with `setWord`, `outputItems`, and `natOfBits`). Stages 2 and 3
are run again.
