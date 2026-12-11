# Notes on `Problem.lean` (Lemma 7.2)

Paper: Amezian El Khalfioui and Wijsen, *Computing Range Consistent Answers to Aggregation
Queries via Rewriting* (PODS 2024; full version arXiv:2409.01648).

Lemma 7.2 is about the function problem `GLB-CQA(g())` for
`g() := AGG(r) ← R(x̲, y, r), S₁(y̲, x), S₂(y̲, x)`. The aggregate operator `F_AGG` is fixed
and can be any aggregate operator with a descending chain. `Problem.lean` defines the decision
problem the proof uses: given `db` and a finite multiset `X` of numbers, is `⟦GLB-CQA(g())⟧_db = F_AGG(X)`?

## Declarations and the paper's definitions they formalize

| Lean | Paper |
|---|---|
| `Param` | An aggregate operator (Sec. 5.1, "(positive) aggregate operator") with a descending chain (Def. 7.1). Field `F` is the operator, `F 0` is `f₀`, `nonneg` is "`F(X) ∈ ℚ≥0` if `X ≠ ∅`", and `descendingChain` is Def. 7.1: `∃ s t ∈ ℚ≥0, ∀ i, F{{s, i#t}} > F{{s, (i+1)#t}}`. |
| `Instance` | The measured input: a database instance over `R, S₁, S₂` (Sec. 3, "database instance") plus the multiset `X` that gives the candidate value `F_AGG(X)`. |
| `bits`, `size` | Standard encoding size. Each fact counts 1, plus the binary length of every number in it (constant codes, numerator, denominator). Each element of the target multiset counts the same way. |
| `DB` | A database instance (a finite set of facts) over the schema of `g()`. `R` has signature `(3, 1, {3})`; `S₁` and `S₂` have signature `(2, 1, ∅)`. |
| `DB.Sub` | `⊆` between database instances. |
| `DB.Consistent` | "consistent": no two distinct key-equal facts (Sec. 3). The key is the first position of each relation. |
| `IsRepair` | "repair": a `⊆`-maximal consistent subset (Sec. 3). |
| `embeddings` | The embeddings (valuations over `{x, y, r}`) of the body `R(x, y, r) ∧ S₁(y, x) ∧ S₂(y, x)`. Each one is identified with the triple `(θx, θy, θr)`. |
| `queryValue` | `⟦g()⟧_d = F_AGG({{θ₁(r), …, θₙ(r)}})` over all embeddings (Sec. 1 and Sec. 5.2). The argument is a multiset. This is `f₀` when there is no embedding. |
| `GlbCqaEq` | "`GLB-CQA(g())` returns `v`" (Problem GLB-CQA in Sec. 1; Sec. 5.3). The output is not `⊥`, meaning every repair satisfies `∃x∃y∃r(R(x,y,r) ∧ S₁(y,x) ∧ S₂(y,x))`. In addition, `v` is the minimum of `⟦g()⟧_r` over all repairs `r` (`IsLeast`). |
| `Instance.db`, `Instance.targetMultiset`, `Instance.WellFormed` | Decoding of the measured input. |
| `IsYes` | Yes-instances: well-formed, and `⟦GLB-CQA(g())⟧_db = F_AGG(X)`. |

## Modeling choices

1. **Decision version.** The lemma says that computing `GLB-CQA(g())` is NL-hard. The proof (Appendix J) reduces 2DM: "`GLB-CQA(g())` returns `ℓ` if and only if `M` has a matching", where `ℓ = F_AGG({{s, n#t}})`. So the decision problem is: given `db` and a finite multiset `X` of numbers, does `GLB-CQA(g())` return exactly `F_AGG(X)`? The multiset `X` is part of the measured input, listed element by element; in the proof it is `{{s, n#t}}`. The value `F_AGG(X)` itself is not written in the input: the operator is arbitrary, and its values can be too long to write, or not computable (correction by the experimenters after the first round, see `round1/`).
2. **Target value.** The target is `F_AGG(X)`, a rational number, not `⊥`. If the output is `⊥`, the instance is a no-instance. The multiset `X` may be empty; the target is then `f₀`.
3. **When the output is `⊥`.** Sec. 1 returns `⊥` when "some repair of db falsifies `∃u(q(u))`". Sec. 5.3 phrases this as "some repair `r` with `⟦g⟧_r = f₀`" and then says this happens "if (and only if)" the answer is not consistent. I follow the Sec. 1 formulation. As a result, the value `f₀ = F ∅` never affects `IsYes`.
4. **`f₀`.** The paper says `f₀` is "a constant (not necessarily in ℚ≥0)". I take it to be a rational number (`F : Multiset ℚ≥0 → ℚ`). By note 3, it does not matter.
5. **Positive operators only.** `Param` covers the positive aggregate operators of Sec. 5.1, as the statement of Lemma 7.2 says. The remark in Sec. 7.2 extends the lemma to dual operators; those are not included.
6. **Constants.** `dom` is a denumerable set that contains `ℚ≥0`. Constants in the non-numerical positions (both positions of `S₁`, `S₂` and the first two of `R`) are encoded injectively by natural numbers. The query contains no constants and compares these positions only for equality, so this encoding loses nothing.
7. **Numbers.** The third column of `R` is the numerical column (it holds the aggregated numeric variable `r`), with values in `ℚ≥0`. In the input, a value is a pair `(numerator, denominator)` of natural numbers. A zero denominator is ill-formed, and `IsYes` rejects it (`WellFormed`). The elements of the target multiset are encoded the same way. Pairs that encode the same rational (e.g. `1/2` and `2/4`) decode to the same fact, because a database instance is a set of facts.
8. **Size.** Each number counts the length of its binary representation (`max 1 (Nat.size n)`, so `0` has length 1). Each fact adds 1. The query and the operator are fixed, so they do not count.
9. **Database as three relations.** A database instance is represented by its three relations: the `R`-, `S₁`- and `S₂`-relations. This matches the paper's "finite set of facts" over these three relation names. Key-equality only relates facts of the same relation, so consistency and repairs are stated relation by relation. Maximality, however, is stated for the whole instance.
10. **Embeddings as a multiset.** An embedding is a valuation over `{x, y, r}`, and it is determined by its `R`-fact. The multiset passed to `F` is therefore the image, with multiplicities, of the set of matching `R`-facts under `θ ↦ θ(r)`.
