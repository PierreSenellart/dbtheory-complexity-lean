# Notes on `Problem.lean` (Lemma 7.3)

Source: A. Amezian El Khalfioui and J. Wijsen, *Computing Range Consistent Answers to
Aggregation Queries via Rewriting* (PODS 2024). Lemma 7.3 is about the numerical query
`g() := AGG(r) ← S₁(x, c₁), S₂(y, c₂), T(x, y, r)`. Its primary keys are the first
position of `S₁`, the first position of `S₂` and the first two positions of `T`.

## Which decision problem

GLB-CQA(g()) is a function problem (Section 1, "Problem GLB-CQA(g())"; Section 5.3). The
proof of Lemma 7.3 (Appendix K of the full version) reduces SIMPLE MAX CUT to the question
"is `⟦GLB-CQA(g())⟧_db ≤ F_AGG({{s, K#t}})`?". We therefore define the decision problem as
follows:

> **Input:** a database instance `db` and a finite multiset `X` of non-negative rationals.
> **Question:** is `⟦GLB-CQA(g())⟧_db` a number (that is, not `⊥`) with
> `⟦GLB-CQA(g())⟧_db ≤ F_AGG(X)`?

If the output is `⊥`, the instance is a no-instance, because `⊥` is not a number and so
it is not compared with the bound. In the instances the proof builds, the output is never `⊥`.
The multiset `X` is part of the measured input, listed element by element, because it
depends on `K`: in the proof it is `{{s, K#t}}`. The value `F_AGG(X)` itself is not written
in the input: the operator is arbitrary, and its values can be too long to write, or not
computable (correction by the experimenters after the first round, see `round1/`).

## Declarations

| Lean | Paper |
|---|---|
| `rep i t` | `i#t` (Definition 7.1) |
| `AggregateOperator` | positive aggregate operator (Section 5.1): `F` maps finite multisets of `ℚ≥0` to `ℚ`, and `F(X) ∈ ℚ≥0` for `X ≠ ∅` |
| `IsDescendingChain`, `IsBoundedChain`, `HasBoundedDescendingChain` | Definition 7.1: there are `s, t ∈ ℚ≥0` with `F({{s,i#t}}) > F({{s,(i+1)#t}})` for all `i`. The same chain is bounded: for every `i` there is `mᵢ ∈ ℚ≥0` with `F({{s,k'#t}}) < F({{j#mᵢ, s, k#t}})` for all `j > 0` and all `k' ≤ k ≤ i` |
| `Param` | the fixed part: the aggregate operator, which must have a bounded descending chain (the hypothesis of Lemma 7.3), and the constants `c₁` and `c₂` (which may be equal) |
| `DB` | database instance (Section 3): a finite set of facts, here split into its `S₁`-, `S₂`- and `T`-relations |
| `DB.Sub`, `DB.Consistent` | inclusion of sets of facts; consistent means there are no two distinct key-equal facts (Section 3) |
| `IsRepair` | repair: a `⊆`-maximal consistent subset (Section 3, "Repairs") |
| `embeddings` | the valuations `θ` over `{x, y, r}` with `(r, θ) ⊨` body (Section 1, Section 5.2) |
| `queryValue` | `⟦g()⟧_r = F_AGG({{θ₁(r), …, θₙ(r)}})`, a multiset taken over all embeddings (Section 1) |
| `GlbCqaReturns` | the output of Problem GLB-CQA(g()) (Section 1): `⊥` if some repair falsifies `∃u q(u)`; otherwise `min {⟦g()⟧_r ∣ r a repair}`, stated with `IsLeast` |
| `Instance` | the measured part: the database instance plus the multiset `X` of the bound `F_AGG(X)` |
| `size` | the total binary length of all constants in all facts, plus the elements of `X` |
| `IsYes` | see "Which decision problem" above, plus the condition that numerical values are non-negative |

## Modeling choices

1. **Constants.** `dom` is a countably infinite set of constants. The non-numerical
   constants, including `c₁` and `c₂`, are encoded as natural numbers. Values in the
   numerical column are rationals.
2. **Numerical columns.** The paper does not give the signatures in full. Only the third
   position of `T` is numerical: it holds the aggregated variable `r`. The other positions
   hold `x`, `y`, `c₁` and `c₂`, and the paper's construction fills them with vertices and
   fresh constants (`⊥`, `d`), so we treat them as non-numerical. No variable is shared
   between a numerical and a non-numerical position, so equality between numbers and
   other constants never matters.
3. **Non-negativity.** The paper restricts numerical values to `ℚ≥0` everywhere except in
   Section 7.3. `Instance` stores the `T` values as plain `ℚ`, without a subtype. `IsYes`
   requires every one of them to be `≥ 0`, so an input that contains a negative value is a
   no-instance. (`Rat.toNNRat` is used to pass the values to `F`; it is the identity on
   non-negative values.)
4. **Schema.** A database instance contains only `S₁`-, `S₂`- and `T`-facts. Facts of
   other relations cannot affect the query, its repairs or the value of `g()`.
5. **`⊥` and `f₀`.** We use the definition of Section 1: `⊥` is returned exactly when
   some repair falsifies the body, which is the same as saying the multiset of embeddings
   is empty. Section 5.3 phrases it as "some repair with `⟦g()⟧_r = f₀`". The paper
   notes that this means `⊥` is returned iff the query is not certain, which is the
   intended meaning of both phrasings. As a result, `f₀ = F(∅)` never affects the
   problem. It is modelled as `F 0 : ℚ`, and no constraint is placed on it.
6. **Range of `F`.** `F` takes values in `ℚ` and is non-negative on non-empty multisets,
   following the definition of a positive aggregate operator. Lemma 7.3 is stated for
   aggregate operators, which are positive. Dual operators are not included.
7. **Minimum.** The minimum is the `IsLeast` element of the set of values over all
   repairs. Every database instance has finitely many repairs, and at least one, so this
   minimum exists.
8. **Representation of `db`.** `db` is stored as `Finset`s of tuples: a finite set of
   facts, with no duplicates.
9. **Size.** A natural number `n` counts `⌊log₂ n⌋ + 1` bits. A rational counts one sign
   bit plus the bits of `|numerator|` and of the denominator. The size of an instance is
   the sum, over all facts, of the sizes of their components, plus the sizes of the elements of `X`.
   Every fact therefore contributes at least 2 bits, so the size is at least linear in
   the number of facts.
