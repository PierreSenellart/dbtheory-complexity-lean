# Notes on `Problem.lean`

The file formalizes the decision problems of Theorem 7.2: `CQNext[Σ, V]` for
`V ∈ {V_elem, V^w_elem, V_{Q,D}}`, restricted to ACQs and to `S = ∅`. Section numbers refer to
the full version (`paper/full-version.txt`).

## Definitions and their sources in the paper

| Lean | Paper |
|---|---|
| `Schema` | Relational schema `Σ = (R, arity)` (Sec. 2, "Conjunctive queries"). |
| `Fact`, `Database`, `DatabaseOver` | `R`-tuples `R(a₁,…,a_k)` and a relational database over `Σ`, which is a finite set of tuples over `Σ` (Sec. 2). |
| `Atom`, `CQ`, `CQ.vars`, `CQOver` | A CQ `Q(x̄) ← R₁(x̄₁),…,R_m(x̄_m)` over `Σ`, with `|x̄ᵢ| = arity(Rᵢ)` and with `x̄` made of variables that occur in the body (Sec. 2). `CQ.vars` is the variable set `X` (Sec. 7). |
| `IsHom`, `answers` | Homomorphism from `Q` to `D`, and `⟦Q⟧(D) = {Q(h(x̄)) | h homomorphism}` (Sec. 2). |
| `coverWeights`, `rhoStar` | `ρ*(χ(v))`, the minimum fractional edge cover of the hypergraph induced by `χ(v)` (Sec. 7). |
| `TreeDecomp` | Tree decomposition `(T, χ)` of `Q` with conditions 1 and 2 (Sec. 7). |
| `TreeDecomp.width`, `fhw` | Fractional hypertree width of a decomposition and `fhw(Q)` (Sec. 7). |
| `IsACQ` | "A conjunctive query is called an acyclic CQ (ACQ) iff fhw(Q) = 1" (Sec. 7). |
| `Case` | The three volume assignments listed in Theorem 7.2: `V_elem`, `V^w_elem`, `V_{Q,D}`. |
| `VolumeAssignment` | `V_elem` (Example 3.1), `V^w_elem` (Example 3.3, carrying its weight function `w`), `V_{Q,D}` (Example 3.4). |
| `betaElem`, `betaQD` | Ball functions `β_elem` (Ex. 3.1) and `β_{Q,D}` (Ex. 3.4). |
| `delta` | Volume-based diversity `δ_V(S) = μ(⋃_{a∈S} β(a))` (Sec. 3). It uses the counting measure for `V_elem` and `V_{Q,D}`, and the weighted measure `μ_w(X) = Σ_{a∈X} w(a)` for `V^w_elem` (Sec. 3, "Measures"). |
| `Param`, `caseOf` | The fixed part: the schema `Σ` and the volume assignment `V`. These are fixed in `CQNext[Σ, V]` (Sec. 7). `caseOf` returns the kind of `V`. |
| `Instance` | The input `(D, Q, S)` of `CQNext[Σ, V]` (Sec. 7), plus a threshold `th` for the decision version. |
| `size` | The usual encoding length: bit lengths of all numbers, plus one unit per tuple, atom and list. |
| `IsYes` | The decision version of `CQNext[Σ, V]` with the restrictions of Theorem 7.2. |

## Modeling choices

1. **Decision version.** `CQNext[Σ, V]` is a search problem: output
   `argmax_{t∈⟦Q⟧(D)} δ_V(S ∪ {t})`. Following the paper's convention for decision variants
   (Sec. 6: "deciding if δ_V(S) is above a given threshold th") and the proof of Theorem 7.2,
   which asks whether the returned answer reaches a given value of `δ_V`, the decision problem
   is: given `(D, Q, S, th)`, is there some `t ∈ ⟦Q⟧(D)` with `δ_V(S ∪ {t}) ≥ th`?
   This is equivalent to asking whether the maximum reaches `th`. If `⟦Q⟧(D) = ∅`, the instance
   is a no-instance.
2. **Threshold type.** The threshold is a rational number (`ℚ`), because an instance may not
   contain reals. For `V_elem` and `V_{Q,D}` the values of `δ` are natural numbers. For
   `V^w_elem` they are non-negative reals. The comparison is done in `ℝ`. The size of the
   threshold is the bit length of its numerator and denominator.
3. **Restrictions placed in `IsYes`.** `Instance` holds data only. The following conditions are
   conjuncts of `IsYes`, so an input that violates any of them is a no-instance:
   - `D` is a database over `Σ` (relation names in `Σ`, correct arities);
   - `Q` is a CQ over `Σ` (relation names in `Σ`, correct arities, head variables occur in
     the body);
   - `Q` is an ACQ (the restriction of Theorem 7.2);
   - `S ⊆ ⟦Q⟧(D)` (from the input specification of `CQNext`);
   - `S = ∅` (the restriction of Theorem 7.2).

   `S` is kept as a field so that the instance has the same shape as the paper's input
   `(D, Q, S)`. Since it must be empty, `δ_V(S ∪ {t})` is in effect `δ_V({t})`.
4. **Data values, relation names and variables** are encoded as natural numbers. The paper
   only fixes some set `D` of data values. The counting measure on `2^D` is introduced for
   countable `D`, so `D = ℕ` is used.
5. **Schema.** The schema is an arbitrary set of relation names (in `ℕ`) together with an arity
   map. The paper does not require it to be finite. Relation names and arities are not limited
   beyond what the paper states.
6. **Weight function.** For `V^w_elem`, the weight function `w : D → ℝ≥0` is part of the fixed
   part (`VolumeAssignment.elemW w`), because `V` is fixed. Since every ball is finite, `μ_w` is
   only ever applied to finite sets, where it is the finite sum `Σ_{a∈X} w(a)`. `V_{Q,D}` has
   no fixed data: it is built from the `Q` and `D` of the instance.
7. **Representations.**
   - A database is a list of tuples, read as a set. Membership is all that matters, so
     duplicates have no effect.
   - An answer `Q(ā)` is represented by its value sequence `ā`. `S` is a list of such
     sequences, read as a finite set.
   - A homomorphism is a total map `ℕ → ℕ`; only its values on the variables of `Q` matter.
8. **`β_elem` on answer tuples.** `β_elem` is defined on tuples `R(a₁,…,a_k)`. It is applied to
   answers `Q(ā)` with the same formula `{a₁,…,a_k}`, as in the paper's use of `δ_{V_elem}` on
   `⟦Q⟧(D)`.
9. **`δ_{V_{Q,D}}`** is the cardinality (`Set.ncard`) of the union of the balls `β_{Q,D}(t)`.
   These balls are sets of facts of `D`, so they are finite.
10. **Fractional hypertree width.** The definition follows the paper literally:
    - The hypergraph of `Q` has one hyperedge per body atom: the set of variables of `x̄ᵢ`.
    - `ρ*(B)` is the infimum (`sInf`) of the total weights of non-negative atom weightings that
      cover each `x ∈ B` with weight at least 1. Weighting the hyperedges of the hypergraph
      induced by `B` (`x̄ᵢ ∩ B`) gives the same value.
    - The width of a decomposition is the maximum (`⨆`) of `ρ*` over its bags.
    - `fhw(Q)` is the infimum over all tree decompositions. The paper calls it a minimum.
    - `Q` is an ACQ iff `fhw(Q) = 1`.

    Queries without any variable in their body have `fhw = 0`, so they are not ACQs under this
    literal definition.

    The paper's tree is rooted, but the root plays no role in the width, so a tree is modeled
    as a `SimpleGraph` on `Fin n` that satisfies `IsTree` (nonempty and connected, without
    cycles). Bags are subsets of the variable set `X` of `Q`.

    The paper's simplifying assumption that no `x̄ᵢ` repeats a variable is not imposed on
    inputs. The paper says repeated variables can be removed by preprocessing. Hyperedges are
    sets, so repetitions do not affect the width.
11. **Size.**
    - Each number counts with its binary length, with at least 1 bit.
    - Each tuple, atom and list adds one unit.
    - The threshold counts with the bit lengths of `|num|` and `den`, plus one unit.
