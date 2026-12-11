# Report: `MainStatement` (Lemma 7.3) was not proved

**Verdict.** The proof is blocked by **a gap in the paper's proof that I could not
repair**. The reduction in Appendix K needs, for each input graph, the number
`m_e` (`e = 2|E|`) from the definition of a bounded descending chain (Definition 7.1).
That definition only says that each `m_i` *exists*. For some operators allowed by the
lemma, every admissible `m_i` has a number of bits exponential in `i` (or larger: the
growth can be arbitrary, even non-computable). For those operators the database `db_G`
of the proof is not of polynomial size, so it is not a polynomial-time reduction. In
particular it cannot be a first-order reduction, which is what
`DescriptiveComplexity.NP.Hard` requires. The core fact is checked in Lean
(`report/GapWitness.lean`, see below). I do **not** claim that `MainStatement` or the
paper's lemma is false. I found neither a proof nor a disproof (see "Why not a disproof").

`Proof.lean` is unchanged (it still contains the original `sorry`), so `scripts/check.sh`
does not pass.

## What the formal statement asks

`MainStatement` is `∀ q, NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)`. Here `q` ranges
over *every* positive aggregate operator `F` with a bounded descending chain (plus
`c₁`, `c₂`). In this library, NP-hardness is cofinal hardness under relativized ordered
first-order reductions (`CofinalHard`, `Hierarchy.lean`). So, for each `q`, one fixed
tuple of first-order formulas must map every input of an NP-hard source problem (for
example Max Cut) to an encoded instance of our problem, with all numbers written in
binary over polynomially many bit positions. This matches the paper's definition (any
`F` with a bounded descending chain) and is the faithful reading of "NP-hard". The
problem is not the formalization.

## The paper's proof (Appendix K) and where it breaks

The proof picks `s, t` (the chain) and `m_e ∈ ℚ≥0` with
`F({{s, k'#t}}) < F({{j#m_e, s, k#t}})` for all `j > 0` and `k' ≤ k ≤ e = 2|E|`. It then
adds `T(v, v, m_e)` for every vertex `v`. The correctness argument (the `j = 0`
step) is sound: I checked it by hand and found no other problem. Reading off `V₁`, `V₂`,
the bound `k ≤ e`, and the use of strict monotonicity of the chain all go through. The
missing step is that `m_e` must be *produced by the reduction* from `G`, and nothing
bounds its size or makes it computable:

* Definition 7.1 gives `∀ i, ∃ mᵢ`, with no bound on `mᵢ` in terms of `i`.
* The reduction must output `m_e` for an unbounded `e`, so it needs a uniform
  procedure `e ↦ m_e` with output of polynomial size. For a first-order reduction the
  bits of `m_e` must also be definable by a fixed formula over the input.

### Lean-checked witness (`report/GapWitness.lean`)

Run it with `lake env lean report/GapWitness.lean`. It prints only the axioms
`propext, Classical.choice, Quot.sound`. The file defines

```
Fadv({{1, k#0}}) = 1/(k+2)
Fadv(X)          = 1   if X is not of that shape and some x ∈ X has x ≥ 2^(2^(#0 in X))
Fadv(X)          = 0   otherwise
```

It proves the following:

* `hasBDC : HasBoundedDescendingChain Fadv`, so `paramAdv c₁ c₂ : Problem.Param` is a
  legitimate fixed part of Lemma 7.3.
* `chain_shape`: the only descending chain of `Fadv` is `s = 1`, `t = 0`.
* `m_large` / `m_bits` / `gap_any_chain`: for every chain `s, t` of `Fadv` and every `i`,
  every `m` admissible for index `i` satisfies `m ≥ 2^(2^i)`, hence
  `Problem.ratBits m > 2^i`.

So for `q = paramAdv c₁ c₂`, the database `db_G` of Appendix K contains a number of
more than `2^(2|E|)` bits, and `Problem.size db_G` is exponential in `|G|`. The function
`2^(2^i)` can be replaced by any faster-growing function, including a non-computable
one. The same file then shows that no polynomial-size (let alone first-order) choice of
`m_e` exists.

## Why I could not repair the gap (sketch, not checked in Lean)

The only facts available about an arbitrary `F` are the following:

1. `F({{s, k#t}})` is strictly decreasing in `k`.
2. For `m ∈ Mᵢ`: `F({{j#m, s, k#t}}) > F({{s, k'#t}})` for `j ≥ 1` and `k' ≤ k ≤ i`.
3. `F ≥ 0` on non-empty multisets.

On every other multiset, an adversarial `F` is free. A reduction has to make sure that
every repair's multiset of answers has an `F`-value whose comparison with `F(X)` is
forced by (1)–(3). Otherwise the adversary can make that repair the minimum and flip
the answer.

* **Using only `s` and `t`.** The number of embeddings is monotone in the choices
  `S₁(a, c₁)` and `S₂(b, c₂)`, and a `T`-conflict between `t` and another value is always
  resolved in favour of `t`. So the minimum is reached by a greedy repair, and the
  question is not NP-hard by this route.
* **Using one fixed `m ∈ M_I` (constant `I`).** Fact (2) only controls repairs with an
  `m`-answer and at most `I` `t`-answers. Because embeddings are monotone, the repair
  that picks `c₁`/`c₂` everywhere contains an `m`-answer (if any can occur) together with
  *all* `t`-answers. So the number of `t`-keys must be at most `I`. Then the question
  "is there a repair with no `m`-answer and at least `K ≤ I` `t`-answers" asks about
  boundedly many facts and is first-order: guess the facts, then check non-certainty of
  an acyclic query.
* **Using `m ∈ Mᵢ` for unbounded `i`.** This needs a uniform, polynomial-size
  `i ↦ mᵢ`, which `Fadv` rules out (proved above).
* **Choosing `X` cleverly.** If `X` is not of the form `{{s, K#t}}`, then (1)–(3) give
  no comparison between `F(X)` and the values of non-chain repairs, so the answer is
  not determined.

The proof would go through for operators where a single `m` lies in every `Mᵢ`, or
where `i ↦ mᵢ` is first-order definable in binary, as for the paper's own examples
(`AVG` with `mᵢ = i + 2`, `PRODUCT` with `mᵢ = 2^(i+1)`; these are polynomial-size, and
definable given enough arithmetic on the bit positions). But `MainStatement` quantifies over all such operators, and so does
Lemma 7.3.

## Why not a disproof

Showing that `MainStatement` fails for `q = paramAdv` would mean showing that some NP
problem has no first-order reduction to `Spec.problem q`. The problem always contains
cardinality comparison: one `S₁`/`S₂`/`T` gadget per element against `X = {{s, K#t}}`
already decides `|A| ≥ K`. So it is not first-order definable, and no known
unconditional lower-bound technique would separate it from NP-hardness. Whether
GLB-CQA(g()) is NP-hard for `Fadv` (or for faster-growing variants) is therefore left
open. I classify the obstacle as a gap in the paper's proof: the lemma as stated may
still be true, but its proof covers only operators whose `m_e` can be produced in
polynomial time, which is not part of its hypothesis.

## Files

* `report/GapWitness.lean`: the adversarial operator and the Lean-checked lower bound
  on every admissible `mᵢ`. It is outside the build roots, so the build is unaffected.
* `Proof.lean`: unchanged.
