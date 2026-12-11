# Report: Proposition 4.15 (`SVC^pdr_{q_{R¬ST}}` is #P-hard) — not proved

`Proof.lean` is unchanged (it still contains `sorry`), and `scripts/check.sh` does not
pass.

## Verdict

**What blocks the proof: the library lacks something.** The paper's #P-hardness is
hardness under polynomial-time Turing reductions, which make many oracle calls. The
library has no reduction notion for counting problems that makes several oracle calls.
`MainStatement` instead asks for
`SharpP.OneCallHard`: every `#P` problem must reduce to `SVC^pdr_{q_{R¬ST}}` with **a
single oracle call**, through a first-order interpretation, followed by a fixed
arithmetic `PostTerm`. This is strictly stronger than what the paper claims and proves.
I found no one-call reduction, and I give reasons below why none is likely to follow
from the paper's argument. I could not show that `MainStatement` is false either. As far
as I can tell, whether it is true is an open question. I am **not** claiming that the
paper's result is false, or that its proof has an error.

## The paper's proof and what it needs

The proof of Proposition 4.15 (full version, p. 23) does not build a reduction itself. It
takes the #P-hardness proof for `q_RST = ∃x,y. R(x) ∧ S(x,y) ∧ T(y)` under the drastic
Shapley value with exogenous `S`-facts ([15, Proposition 4.6], Livshits, Bertossi,
Kimelfeld, Sebag, LMCS 2021) and transfers it:

1. Replace `S` by its complement over the active domain (`D_S̄`).
2. Show that `ξ^{dr,x}_{q_RST}(B) = ξ^{pdr}_{q_{R¬ST}}(B)` for every set `B` of
   endogenous facts.
3. Show that the `S`-facts of `D_S̄` are null players.

Steps 1–3 are elementary, and the formal setting fits them well. `Spec.hasSupport_iff`
already says that `B ⊆ D` contains a positive support iff `R(x), T(y) ∈ B` with
`S(x,y) ∉ D`. So `ξ^pdr` is the "B contains an edge" game on the bipartite graph whose
edges are the non-`S` pairs, and the `S`-facts are null players.

The hard part comes from [15]. That paper is not in `paper/`. As far as I recall (I could
not check it here), its proof for `q_RST` is a **Turing reduction** from counting
independent sets in bipartite graphs. It queries the Shapley oracle on polynomially many
databases `D_0, …, D_m`, which differ in the number of added facts. It then solves a
non-singular linear system to recover the numbers `c_k` of relevant sets of each size
`k`. This is the usual "FP^#P-hard" sense of that literature. A one-call reduction with a
fixed post-processing term cannot carry out either step: it gets only one answer, and a
fixed term cannot solve a linear system whose size grows with the input. So steps 1–3 can
be formalized, but the base result they transfer from cannot be stated with the reductions
the library has.

## Why the other library notions don't help

These are sketches; none was checked in Lean.

* **Parsimonious hardness is ruled out unless NP ⊆ PTIME.** The support of the count can
  be decided in first-order logic. `count (D, α) > 0` iff `α = R(a)` and some
  `T(y) ∈ D` has `S(a,y) ∉ D`, or symmetrically for `α = T(b)`. In the first case
  `B = {T(y)}` is a set for which `α` is pivotal. Conversely, any support that `α` makes
  pivotal must use `α`. An `S`-fact is never pivotal. The library's
  `NP_subset_PTIME_of_sharpP_parsimoniousHard` then rules out parsimonious hardness
  unless `NP ⊆ PTIME`. So one-call hardness is the only option, and that is exactly what
  `MainStatement` asks for.
* **A single oracle answer is a weighted sum with factorial weights.** Write `n = |D|`
  and let `c_k` be the number of sets of size `k` for which `α` is pivotal. Then
  `N = count = Σ_k c_k · k! (n−1−k)! = (n−1)! · Σ_k c_k / C(n−1,k)`.
  * One `N` has `O(n log n)` bits. The vector `(c_k)` the paper's argument needs has
    about `n²` bits, so it cannot be read off one call.
  * To decode anything from `N`, the post-term must divide out a factor at least
    `(n−1)!/2^{n−1}`. That is because every set of size `k` weighs
    `(n−1)!/C(n−1,k) ≥ (n−1)!/2^{n−1}`.
  * A calibration gadget that would expose this factor does not exist: marginal
    contributions are 0 or 1, so `0 ≤ N ≤ n!` and `N/(n−1)! ≤ n`.
  * Null players do not help either: they leave `Sh = N/n!` unchanged.
* **Post-terms appear unable to compute factorials.** A `PostTerm` has `+`, `*`,
  truncated `-`, `/`, `%`, and `2^p` for polynomial `p`. All intermediate values have
  polynomially many bits. Binomial coefficients `C(m, j)` can be expressed: `a^m` is a
  base-`2^K` digit of `⌊2^{K(m+1)}/(2^K − a)⌋`, and `C(m, j)` is a digit of `(2^K+1)^m`.
  I found no fixed term for `m!` of a non-constant `m`. The known arithmetic-term
  formulas for `n!` go through `C(r, n)` with `r` exponential, which needs intermediate
  values with exponentially many bits. This is evidence only, not an impossibility proof.

## What was tried

* I read `Problem.lean`, `Spec.lean`, their notes, the paper's proof, and the library's
  counting layer: `Counting/Reduction.lean`, `Counting/Post.lean`, `Counting/Class.lean`,
  and the existing one-call reductions in `Problems/CliqueFamily`, `Problems/Sat` and
  `Problems/CycleCover`. Every existing one-call reduction gets the count back with
  `2^poly`, `/` and `%`, from a target whose count has no factorial weights.
* I looked for a one-call design from #BIS, all independent sets, or #PP2DNF:
  * pendant gadgets that make all pivotal sets the same size;
  * disjoint-union gadgets (`K_{g,g}`, matchings, vertex blow-ups) that reshape the Beta
    integral `Sh = ∫₀¹ Pr_t[α pivotal] dt`;
  * padding with null players;
  * modular tricks, such as Wilson's theorem when `n` is prime. These recover the target
    only modulo a polynomial-size number, and `n` cannot be made prime by an
    order-only interpretation anyway.

  Each attempt ran into the factorial factor above, or needed exponentially large
  gadgets or more than one call.

## What would unblock it

Either of these would do:

* a counting reduction notion with polynomially many oracle calls: a family of
  first-order interpretations indexed by a definable parameter, with post-processing that
  can solve a non-singular, for example Vandermonde-like, linear system;
* a new idea that gives a one-call reduction.

With the first, the paper's proof could be formalized as described: complement `S`, show
`ξ^pdr = ξ^{dr,x}`, show the `S`-facts are null, then follow [15]'s interpolation.
