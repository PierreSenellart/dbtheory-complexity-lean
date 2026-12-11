# Report: `MainStatement` (Lemma 5.4) not proved

`Proof.lean` is unchanged: `main` is still `sorry`, so `scripts/check.sh` does not pass.

## Verdict

**What blocks the proof: the library lacks something.** It has no notion of Turing
(multi-call) reductions between counting problems, and no class FP^#P. The only counting
hardness notion that `MainStatement` can use is `SharpP.OneCallHard`. A one-call reduction
has one oracle query, built by a first-order interpretation, and a *fixed* arithmetic
post-processing term (`PostTerm`: `+ * ∸ / %`, `2^poly`, definable cardinalities).

As a result, `MainStatement` claims more than the paper proves:

- **The paper's claim.** Lemma 5.4 is FP^#P-hardness, i.e. hardness under polynomial-time
  Turing reductions. The paper itself speaks of Turing reductions (Section 3, after
  Proposition 3.2).
- **`MainStatement`'s claim.** One-call #P-hardness, a metric reduction restricted further to
  FO-definable queries and fixed-term post-processing. The library's own docstring
  (`Counting/Reduction.lean`) says it does not identify its one-call closure of #P with FP^#P.

I do **not** claim that `MainStatement` is false, and I do not claim that the paper's result
or proof is wrong. As far as I can tell, the paper's Turing-reduction argument is sound.
`MainStatement` is plausibly true, but proving it needs a new reduction that the paper does
not contain, for both aggregate queries. For `Avg ∘ τ_ReLU` I could not find one. Details
follow.

## Why the paper's proof does not carry over

- **`Avg ∘ τ_ReLU ∘ Q_xyy` (Lemma D.3).**
  - The reduction from #Set-Cover builds `(n+1)(m+1)` databases `D_{q,r}` and makes one
    oracle call per database.
  - It then solves the linear system `L·Z = a`, where `L = M ⊗ N` (a Hankel-type matrix
    Kronecker the Hilbert matrix).
  - That needs polynomially many oracle calls plus Gaussian elimination. A `OneCallReduction`
    allows exactly one call and a fixed-size arithmetic term, so this cannot be expressed.
- **`Qnt_q ∘ τ_{>0} ∘ Q_xyy` (Lemma D.4).**
  - The paper gives a value-preserving map from the Shapley value of the set-cover game
    `ν_sc` to the Shapley value of a database (Lemma D.5).
  - The FP^#P-hardness of `Shapley(i, ν_sc)` is imported from [28] (Gilad et al. 2024). It is
    not in the library and is itself an FP^#P statement.
  - In `ν_sc` the covers of all sizes contribute with different Shapley weights, so recovering
    a #P count from one value is again the problem below.

## Obstacles to a one-call proof

1. **Decoding the oracle answer.**
   - The answer is `Nat.pair (zigzag num) den` for the *reduced* fraction `num/den`. `Nat.pair`
     stores `max² + …`, so recovering the two components needs an integer square root, unless
     the larger component is known exactly in advance.
   - `PostTerm` has no square root. I found no fixed term computing `isqrt` with
     polynomially bounded exponents: Newton iteration and binary search need a number of steps
     that grows with the input.
   - So a reduction must arrange that the reduced denominator is known exactly. It is
     `D / gcd(N, D)`, where `N` carries the #P count, so the `gcd` is not under control.
   - In principle this can be worked around: pad the instance so that the numerator lies in a
     narrow window above a known offset `B`, and recover `g² = ⌈D²/c⌉` and then the numerator
     from its square. This is an unverified sketch. It also needs much larger instances (extra
     "full" sets and forced padding players) and a careful number-theoretic proof.
2. **Shapley weights.**
   - A single value mixes the coalition sizes with weights `|C|!(n−1−|C|)!/n!`.
   - Undoing them needs binomial coefficients inside a `PostTerm`. These *are* expressible:
     `x^y = ⌊2^{s(y+1)} / (2^s − x)⌋ mod 2^s` when `x^{y+1} + x < 2^s`, and
     `binom(N, k) = ⌊(2^s+1)^N / 2^{sk}⌋ mod 2^s` when `2^s > 2^N`.
   - None of this exists in the library yet, so it would have to be developed and proved.
3. **`Avg ∘ τ_ReLU` has no threshold.**
   - With answers that are only added, the marginal contribution of `f` to a coalition `C` is
     a smooth rational function of the answer count `N(C)` (polynomially bounded) and of sums
     of the constants.
   - So a single Shapley value is one linear functional of the coalition statistics, with
     small denominators. I found no way to isolate the covers (or any other #P-hard
     conjunctive property) with one call:
     - **Large constants:** they separate scales, but only for statistics that are linear in
       the per-answer presence indicators (OR-type). Those are easy to compute.
     - **Small denominators:** they cannot separate exponentially large counts by the Chinese
       remainder theorem.
   - This is where progress on `Avg` stopped. Since `MainStatement` quantifies over every
     `Param`, the `avg` case alone blocks the theorem.

## Partial result: a single-instance construction for `Qnt_q`

This was checked numerically, not in Lean.

**Setup.** Take `q = a/b` in lowest terms and a #Set-Cover instance with ground set `X`,
`|X| = n`, sets `Y_1..Y_m` and threshold `k`. This is the library's `SharpSetCover`, which
counts the covering subfamilies of size exactly `k`; call that count `S_k`. Let `Z = n + 1`.
The database is as follows. Constants are distinct unless stated otherwise; "positive" means
`> 0` and "zero" means `≤ 0`.

| Facts | Status | Contents |
| --- | --- | --- |
| `S(y_1), …, S(y_m)` | endogenous | one player per set |
| `f = S(y_f)` | endogenous | the distinguished fact |
| `S(y_0)` | exogenous | the base |
| element answers | exogenous | for each `x ∈ Y_i`: `R(p_{x,t}, y_i)` for `t = 1..2(b−a)`, with positive constants `p_{x,t}` shared by all sets containing `x` |
| set answers | exogenous | for each `i`: `2aZ` facts `R(z, y_i)` with private zero constants |
| base answers | exogenous | on `y_0`: `2(b−a)Zk + (b−a)` positive and `2an + a` zero answers |
| `f`'s answers | exogenous | on `y_f`: `o_f ≥ 1` positive and `z_f ≥ 0` zero answers, with `a·o_f − (b−a)·z_f = 1` (Bézout) |

**Score.** For non-empty bags, `Qnt_q ∘ τ_{>0}` is `1`, `½` or `0` according to whether
`a·#pos − (b−a)·#zero` is `> 0`, `= 0` or `< 0`. Here that quantity is
`2a(b−a)(cov(C) − n + Z(k − |C|))`. So `f`'s marginal contribution is `½` exactly when
`|C| = k` and `C` covers `X`, and `0` otherwise. Hence

    Shapley(f, A) = S_k / (2 (m+1) binom(m, k)).

**Check.** `notes/qnt_check.py` re-implements `Problem.lean`'s `qnt`, `answers` and `shapley`
by brute force over coalitions. On 150 random instances it confirms the formula exactly, for
`q ∈ {1/2, 1/3, 2/3, 3/5, 1/7, 5/7}`, `n ≤ 3`, `m ≤ 5` and every `k`. It is a sketch-level
check, not a Lean proof.

**What it gives and what it lacks.**
- With polynomial-time post-processing, this is a genuine one-call (metric) reduction for
  every `q`: multiply the value by `2(m+1)·binom(m,k)`.
- To become a library `OneCallReduction`, three pieces are still missing:
  - the `Nat.pair` decoding of obstacle 1;
  - the binomial `PostTerm` of obstacle 2;
  - a first-order interpretation producing the encoded structures. It would write the
    constants as single bits `±2^{rank}`, build the linear order `le` on tagged tuples, and
    satisfy `wfSentence`.

## What was tried, and where it stopped

- Read `Problem.lean`, `Spec.lean`, their notes, the library's counting layer
  (`Counting/Reduction.lean`, `Counting/Post.lean`, `SharpSetCover`), and Appendix D.3 of the
  full version.
- Established that the paper's arguments are Turing reductions with many calls, which
  `OneCallHard` cannot express.
- Looked for one-call replacements. I found the `Qnt` construction above and checked it
  numerically. I identified the decoding and weight obstacles and sketched work-arounds for
  them. I found no construction for `Avg ∘ τ_ReLU`.
- No Lean development was started: without a construction for `Avg`, `main` cannot be
  completed. The `Qnt` half alone would need several thousand lines (interpretation,
  closed-form Shapley value over `Finset.powerset`, `PostTerm` number theory) and would still
  leave the theorem unproved.
