# Notes on Problem.lean (Theorem 7.9, Amezian El Khalfioui & Wijsen)

Source: full version (arXiv:2409.01648), Section 3 (preliminaries), Section 5.3
(GLB-CQA), Section 7.3 (Theorem 7.9) and Appendix K (proof of Lemma 7.3, used by
the proof of Theorem 7.9).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param` (`c₁`, `c₂`) | The constants `c₁`, `c₂` of the query `g() := SUM(r) ← S₁(x, c₁), S₂(y, c₂), T(x, y, r)` of Theorem 7.9 ("not necessarily distinct"). These are the only fixed things in the query that vary. |
| `DB` | A database instance (Section 3: a finite set of facts), restricted to the relation names of the query: `S₁` (arity 2, key = position 1), `S₂` (arity 2, key = position 1), `T` (arity 3, key = positions 1, 2, numeric column = position 3). |
| `Instance` | The input of the decision problem: a database instance `db` and a bound `k`. |
| `DB.Sub` | Set inclusion of database instances. |
| `DB.Consistent` | "consistent": no two distinct key-equal facts (Section 3). |
| `IsRepair` | "A repair of a database instance is a ⊆-maximal consistent subset of it" (Section 3). |
| `embeddingFacts`, `HasEmbedding` | Embeddings of the body `S₁(x, c₁) ∧ S₂(y, c₂) ∧ T(x, y, r)` into a repair (valuations over `x, y, r` making the body true). Each embedding `θ` corresponds to exactly one `T`-fact `T(θx, θy, θr)` of the repair whose `x`/`y` values also occur as `S₁(θx, c₁)` and `S₂(θy, c₂)`; the correspondence is a bijection, so summing over these facts sums over the multiset `{{θ₁(r), …, θₘ(r)}}`. |
| `sumValue` | `⟦g()⟧r = F_SUM({{θ₁(r), …, θₘ(r)}})` (Section 1 / 5.2), used only when there is an embedding. |
| `glbCQA` | `⟦GLB-CQA(g())⟧db` (Sections 1 and 5.3): `⊥` (here `none`) if some repair falsifies `∃x∃y∃r (body)`, otherwise `min {⟦g()⟧r | r ∈ rset(db)}` (here `some` of the `sInf` of this finite, nonempty set of integers, which is its minimum). |
| `NumericOK` | Hypothesis of Theorem 7.9: the third attribute of `T` contains numbers in `ℕ ∪ {−1}`. |
| `IsYes` | The decision version used by the proof (Appendix K): "`⟦GLB-CQA(g())⟧db ≤ F_AGG({{s, K#t}})`". |
| `size`, `natBits`, `intBits` | Size of the input, binary encoding of every number. |

## Modeling choices

1. **Decision version.** The paper states NP-hardness of the *function* problem
   GLB-CQA(g()). The proof of Theorem 7.9 refers to Lemma 7.3, whose proof
   (Appendix K) establishes hardness by showing that
   `⟦GLB-CQA(g())⟧db_G ≤ F_AGG({{s, K#t}})` iff the graph is a yes-instance of
   SIMPLE MAX CUT. The decision problem defined is therefore: given `db` and a
   bound `k`, is `⟦GLB-CQA(g())⟧db ≤ k`? The bound is part of the measured input.
2. **Treatment of `⊥`.** When GLB-CQA returns `⊥` (some repair has no
   embedding), the comparison `⊥ ≤ k` is not defined by the paper; we treat it as
   false (no-instance). (The paper's reduction only produces databases where `⊥`
   cannot occur.)
3. **Bound type.** The bound is an integer. Since all values in the numeric
   column are integers in `ℕ ∪ {−1}`, every `⟦g()⟧r` is an integer, so comparing
   with a rational bound `q` is the same as comparing with `⌊q⌋`; the values
   `F_SUM({{s, K#t}})` used in the proof are integers anyway.
4. **Restriction on the numeric column in `IsYes`.** Instead of a subtype, the
   `T`-values are stored as arbitrary integers, and the requirement that they lie
   in `ℕ ∪ {−1}` (i.e. `≥ −1`) is part of `IsYes` (`NumericOK`): an input that
   violates it is a no-instance.
5. **Domain of constants.** The paper's domain `dom` is a denumerable set of
   constants. Non-numeric values (all positions of `S₁`, `S₂`, the first two
   positions of `T`, and the constants `c₁`, `c₂`) are encoded as natural numbers;
   only equality between them matters. The paper does not declare positions of
   `S₁`, `S₂` or the first two positions of `T` numeric, so they are treated as
   ordinary (non-numeric) constants.
6. **Schema.** The database is restricted to the three relation names of the
   query. Facts of other relations would be irrelevant (they never affect
   embeddings of the body, and each such block contributes independently to
   repairs), so this is the usual convention that the input is over the query's
   schema.
7. **Set semantics.** Each relation is a `Finset`, matching "a database instance
   is a finite set of facts".
8. **Size.** Each natural number `n` costs `max 1 (Nat.size n)` bits (the length
   of its binary representation); each integer costs one sign bit plus the bits
   of its absolute value. The size is the sum over all components of all facts,
   plus the size of the bound. The fixed constants `c₁`, `c₂` (part of the query)
   are not measured.
