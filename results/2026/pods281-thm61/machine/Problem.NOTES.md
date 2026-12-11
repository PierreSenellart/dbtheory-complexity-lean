# Notes on `Problem.lean` (Theorem 6.1, problems `CQEval[Σ, V, Q]`)

All references are to the full version (`paper/full-version.txt`).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Schema` | Section 2, “Conjunctive queries”: a schema `Σ = (R, arity)`. |
| `Tuple`, `Database`, `Database.IsOver` | Section 2: a tuple `R(a₁,…,a_k)` with `k = arity(R)`; a relational database over `Σ` is a finite set of tuples over `Σ`. |
| `CQ`, `CQ.IsOver` | Section 2: a CQ `Q(x̄) ← R₁(x̄₁),…,R_m(x̄_m)` over `Σ`, with `Rᵢ ∈ R`, `|x̄ᵢ| = arity(Rᵢ)`, and the head variables occurring in the body. |
| `CQ.IsHom`, `CQ.answers` | Section 2: homomorphisms from `Q` to `D`, and `⟦Q⟧(D) = {Q(h(x̄)) | h a homomorphism}`. |
| `VolumeAssignment` | Section 3, the five volume assignments named in Theorem 6.1: `V_elem` (Ex. 3.1), `V_pos` (Ex. 3.2), `V^w_elem`, `V^w_pos` (Ex. 3.3), `V_{Q,D}` (Ex. 3.4). |
| `ballElem`, `ballPos`, `ballProv` | The ball functions `β_elem`, `β_pos`, `β_{Q,D}` of Examples 3.1, 3.2, 3.4. |
| `diversity` | Section 3, “The volume-based framework”: `δ_V(S) = μ(⋃_{a∈S} β(a))`, with `μ_count` (counting measure) or `μ_w` (weighted measure, Section 3 “Measures”). |
| `Case` | The five values of `V` listed in Theorem 6.1. |
| `Param`, `caseOf` | The fixed part of `CQEval[Σ, V, Q]` (Section 6): schema `Σ`, volume assignment `V`, CQ `Q` over `Σ`; the case is the kind of `V`. |
| `Instance` | The input of `CQEval[Σ, V, Q]`: a database `D` and `k ≥ 1`, plus the threshold `th` of the decision variant. |
| `size` | Standard encoding size of the instance (see below). |
| `IsYes` | The decision variant of `CQEval[Σ, V, Q]` stated in Section 6 just before Theorem 6.1: “deciding if `δ_V(S)` is above a given threshold `th` for some `S ⊆ ⟦Q⟧(D)` subject to `|S| = k`”. |

## Modeling choices

1. **Decision version.** The paper defines `CQEval[Σ, V, Q]` as an optimization problem
   (output an `argmax`). It says the NP-hardness applies to its decision variant, which
   asks whether `δ_V(S)` is above a threshold `th` for some `S ⊆ ⟦Q⟧(D)` with `|S| = k`.
   `IsYes` formalizes that variant. The paper does not say whether “above” is strict. It is
   read as `δ_V(S) ≥ th`, which is how the proof of Theorem 6.1 uses it: the threshold `4k`
   (or `6k`) is the largest possible value and is reached exactly.
2. **The case `k > |⟦Q⟧(D)|`.** For the optimization version, the paper implicitly outputs
   all of `⟦Q⟧(D)` in this case. The decision variant as stated requires `|S| = k`, so such
   instances are no-instances here.
3. **Threshold type.** The paper does not say what kind of number `th` is. It is a rational
   (`ℚ`), because with real weights the diversity values are real numbers, and a real
   number cannot be part of an instance. It is compared with `δ_V(S)` in `ℝ`. Negative
   thresholds are allowed (they are trivially met whenever a `k`-subset exists).
4. **Input conditions moved to `IsYes`.** The paper requires `D` to be a database over `Σ`
   and requires `k ≥ 1`. `Instance` carries only raw data (a finite set of
   `(relation name, value list)` pairs, `k : ℕ`, `th : ℚ`). Both conditions are conjuncts
   of `IsYes`, so an input that violates them is a no-instance.
5. **Data values, variables, relation names.** The paper fixes an unspecified set `𝔻` of
   data values and a set `X` of variables disjoint from it. Both are modeled by `ℕ`. They
   live in separate syntactic places, so disjointness holds automatically. Relation names
   are natural numbers too.
6. **Schema.** `R` is a `Set ℕ`, because the paper does not require it to be finite.
   `arity` is a total function `ℕ → ℕ`, and its values outside `R` are irrelevant.
7. **Answer relation.** Every answer is a `Q`-tuple with the same fixed name `Q`. An answer
   `Q(ā)` is therefore represented by its value list `ā`. The ball functions `β_elem` and
   `β_pos` ignore the relation name, so nothing is lost. The answer name `Q` is not required
   to belong to `Σ`, and its arity is the length of the head.
8. **Well-formedness of the fixed part.** `Param` includes a proof that `Q` is a CQ over
   `Σ`, as the paper requires for `CQEval[Σ, V, Q]`. (This proof field is in the fixed
   part, not in `Instance`.)
9. **Positions in `β_pos`.** Positions are numbered from `1`, as in the paper:
   `β_pos(R(a₁,…,a_k)) = {(a₁,1),…,(a_k,k)}`.
10. **Weights.** `V^w_elem` and `V^w_pos` are fixed together with their weight functions
    `w : 𝔻 → ℝ≥0` and `w : 𝔻 × ℕ → ℝ≥0` (Example 3.3; the weighted measure of Section 3
    takes values in `ℝ≥0`). The weights are part of `Param`, not of the instance. Every
    union of balls of a finite set of tuples is finite. So the weighted measure (the
    supremum of finite partial sums) is the finite sum, and the counting measure is the
    cardinality. Both are therefore finite and are computed as such in `diversity`.
11. **`V_{Q,D}`.** This volume assignment depends on the query and the database. It is
    built from the query `Q` of the fixed part and the input database `D` (Example 3.4
    defines it for the same `Q` whose answers form the universe). Its value is the number
    of tuples of `D` in the union of the provenance balls, computed with `Set.ncard` (the
    union is a subset of the finite set `D`).
12. **Size.** A number is counted by the length of its binary representation (`bitLen`,
    which is `1` for `0`). A tuple `R(a₁,…,a_k)` costs `bitLen R + Σ bitLen aᵢ + 1`. The
    database costs the sum over its tuples. `k` costs `bitLen k`. `th = p/q` (in lowest
    terms) costs `1 + bitLen |p| + bitLen q`, the `1` being a sign bit. The paper gives no
    number in unary.
