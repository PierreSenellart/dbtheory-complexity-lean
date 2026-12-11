# Report: `theorem main : MainStatement` was not proved

`Proof.lean` is unchanged; `scripts/check.sh` does not pass.

## Verdict

**What blocks the proof: the library lacks something.** It has no multi-call (Turing)
counting reductions. The paper's FP^#P-hardness is stated and proved under exactly those
reductions. `MainStatement` asks for something different: `SharpP.OneCallHard`, which is
hardness under *one-call* reductions. In those, there is a single oracle call on a
first-order-interpreted instance, followed by a fixed arithmetic `PostTerm`.

- The paper's proof uses polynomially many oracle calls in every branch, so it cannot be
  carried out in the library.
- I did not find a one-call reduction to replace it.
- I do **not** claim that `MainStatement` is false. I have no argument for that, and refuting
  it would amount to showing that these Shapley problems are not one-call #P-hard, which is
  far beyond current techniques. Its truth is open as far as I can tell. It is a strictly
  stronger claim than the paper's.
- I found nothing indicating that the paper's result, which is FP^#P-completeness under
  Turing reductions, is false.

Nothing below was checked in Lean. It is an analysis of the paper's proof against the
library's definitions (`DescriptiveComplexity/Counting/Reduction.lean`,
`DescriptiveComplexity/Counting/Post.lean`).

## Why the paper's proof cannot be followed

`MainStatement` requires, for every case `(Q, α)`, a parameter `p` (schema and τ) such that
*every* #P problem `C` has a `OneCallReduction` to `(Spec.problem p).restrict (wfSentence p)`.
That means:

1. one relativized ordered first-order interpretation `I`, mapping an instance `A` of `C` to a
   single structure that encodes one database and one fact; and
2. a fixed `PostTerm` such that `C A = post.eval A (ratCode (Shapley value of that one instance))`.

`PostTerm` allows only `+`, `*`, truncated `-`, `/`, `%`, polynomial terms (definable
cardinalities), and `2^p` for polynomial `p`. There is no iteration, no factorial, no
integer square root, and no linear-system solving.

The paper's proof of Thm 5.1(2), full version, has three parts. All of them are Turing
reductions:

- **Q not all-hierarchical** (Theorem 3.3, via Proposition 3.2). This branch rests on
  Livshits et al. [40, Thm 4.8], the FP^#P-hardness of the Shapley value for non-hierarchical
  Boolean CQs. That result is external to the paper and missing from the library, and its
  proof uses many calls with interpolation. If Q is Boolean, τ is a constant `c`, and the
  problem is exactly `c ·` (Shapley value of a Boolean CQ). So no choice of τ avoids needing
  that hardness in one-call form.
- **Avg** (Lemma 5.3 + Lemma D.3). The reduction from #Set-Cover queries the oracle on
  `(n+1)(m+1)` databases `D_{q,r}`. It then inverts the linear system `L Z = a`, with
  `L = M ⊗ N` (the Kronecker product of a factorial Hankel matrix and the Hilbert matrix), to
  recover the `Z_{i,j}`. This is intrinsically multi-call, and the inversion cannot be written
  as a `PostTerm`.
- **Qnt_q** (Lemma D.4). This reduces from computing the Shapley value of the Set-Cover game,
  whose FP^#P-hardness is imported from [28, proof of Thm 6.3]. That result is also external,
  absent from the library, and proved by a Turing reduction.

Lemma 5.3 / D.1 transfers the result from `Q_xyy(x) ← R(x,y), S(y)` to an arbitrary
all-hierarchical, non-q-hierarchical `Q₀`. It is a plain instance transformation and would
fit in a one-call reduction. It is the only part of the proof that does.

## What I tried towards a one-call reduction (not successful)

1. **Decoding the oracle's answer.** The answer is `ratCode r = Nat.pair (intCode r.num) r.den`.
   Decoding `Nat.pair` in general needs an integer square root, which `PostTerm` lacks. This
   can be worked around: if the reduced denominator of `r` is a known power of two and the
   numerator is small, the code is `2^{2K} + intCode(num)`, which `%` and `/` can read. The
   same holds if `r` is a known large integer offset plus a small unknown part. But that needs
   a Shapley value whose *reduced* denominator is known. Shapley weights
   `k!(N−k−1)!/N!` and the Avg divisions `1/|Q(D)|` do not give one.
2. **Recovering a #P-hard count from one Shapley value.** Write
   `Shapley(f) = Σ_C w(|C|)·marg(C)` (equivalently `∫₀¹ Pr_p[...] dp`).
   - For Avg with `Q_xyy`, the marginal contribution of `f` is
     `(W·k_C − S_C)/(k_C(k_C+1))`. Here `k_C` is the number of answers and `S_C` the sum of
     their τ-values.
   - Because `S_C` and `k_C` are additive over the facts of a coalition, the numerator is a
     modular (additive) function of the coalition. Whatever τ is chosen, the only
     non-linearity is the factor `1/(k_C(k_C+1))`.
   - So one call yields one rational linear combination `Σ_{i,j} Z_{i,j} · c_{i,j}` of the
     unknown counts. The coefficients have polynomially bounded denominators and are not
     separated like digits in a large base.
   - Padding with `r` "killer" players makes the coefficients behave like `j!/r^{j+1}`.
     Separating digits that way would need `r` exponential, which is not polynomial.
   - Using huge τ-values (`B^j` per player) to tag contributions only moves the same weighted
     sums into separate digits. It never produces an unweighted count.

   I found no gadget that turns a single Shapley value into an unweighted count. Building one
   would be a new research result, not a formalization of the paper.
3. **Infrastructure.** Even with such a gadget, the proof would need several pieces the
   library does not have:
   - a one-call-hard source problem matching the gadget (the library has, e.g., #PP2DNF, #BIS,
     the permanent, and threshold #Set-Cover, but nothing about Shapley values);
   - a first-order interpretation producing `Spec`'s binary encoding of integer constants
     (`argBit`/`argNeg` over positions);
   - a polynomial-time Mathlib `TM2` machine for τ, to discharge `tau_efficient`;
   - a proof that the Shapley sum equals the intended count.

   That is a very large development, and it depends on item 2, which is unsolved.

## Summary

| Question | Answer |
|---|---|
| `MainStatement` false as formalized? | Not shown. Open as far as I can tell, and strictly stronger than the paper's claim (one-call vs. Turing hardness). No counterexample. |
| Paper's result false? | No evidence of that. |
| Gap in the paper's proof? | No gap relative to its own notion (FP^#P under Turing reductions). It relies on external results [40] and [28]. |
| Library lacks something? | **Yes.** Multi-call (Turing) counting reductions, and hence FP^#P-hardness in the paper's sense. Also absent: Shapley-value hardness results ([40], [28]) and linear-system post-processing. The paper's proof needs all of these. |
