# Report: `main : MainStatement` was not proved

**Verdict: the library lacks something.** The paper's proof of Proposition 7.3 (Proposition 60 of
the full version), claim on `q`, is correct. But it is a polynomial-time *Turing* reduction with
`n + 1` oracle calls followed by solving a linear system. `MainStatement` asks for
`SharpP.OneCallHard`, which is hardness under *one-call* reductions: exactly one oracle query,
and the answer is post-processed by one fixed `PostTerm`. The library has no counting-hardness
notion under polynomial-time Turing reductions. Its post-processing terms cannot carry out the
arithmetic the paper's proof needs. I found no other route to a one-call reduction, and I give
below a reason to expect none.

I do **not** claim that `MainStatement` is false. I could neither prove it nor refute it. Nothing
here was checked in Lean. `Proof.lean` is unchanged and still contains `sorry`, so
`scripts/check.sh` does not pass.

## What `MainStatement` asks

`MainStatement` is
`∀ c, ∃ q, caseOf q = c ∧ SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))`.

`CountingClass.OneCallHard` is defined in `DescriptiveComplexity/Counting/Reduction.lean`. It
says that every `#P` problem `D` has a reduction `D ≤ᶜ[≤] C`. Such a reduction is:

* one relativized ordered first-order interpretation, producing **one** instance; and
* one `PostTerm`, with `D A = post.eval A (C (I.MapRel A))`.

A `PostTerm` (`Counting/Post.lean`) is a **fixed** expression. It is built from the oracle's
answer, numerals, first-order definable cardinalities and their sums and products, `2 ^ p` where
`p` is such a polynomial term, and `+`, `*`, truncated `-`, `/` and `%`. It has no factorial, no
iteration, and no way to solve a linear system whose size depends on the input.

## The paper's proof is not a one-call reduction

The paper takes `q₀ = R(x) ∧ S(x,y) ∧ T(y) ∧ P(z)`, with a single endogenous `P`-fact `μ = α`.
Then `ξ^R_{q₀}(X ∪ {μ}) = [X ∪ Dx ⊨ q₁]` and `ξ^R_{q₀}(X) = 0` for `μ ∉ X`. From an instance
`D_in` with `n` endogenous facts it builds `n + 1` instances `D_0, …, D_n` (adding `i` gadget
facts `β_k`). It then:

1. queries the oracle on **each** `D_i`;
2. subtracts the known part `Σ_j c(j, n+i+1)·(C(n+i, j) − C(n, j))`;
3. inverts the `(n+1) × (n+1)` matrix `A = [j!(n+i−j)!/(n+i+1)!]`, invertible through the Hankel
   matrix `[(i+j)!]`, to recover the counts `fgmc_j` of `FGMC_{q₁}`.

I checked these steps and they are sound as a Turing reduction. (`Dx_i ⊭ q₀` holds because no
exogenous `P`-fact exists. Cases (i) and (ii) are exhaustive and exclusive. The gadget constants
are fresh and `q₁` is connected.) There is a slip in the wording: the proof says it reduces
`SVC^dr_{q₁}` but actually reduces `FGMC_{q₁}`. That does not matter, because the two are
equivalent.

The proof cannot be turned into a one-call reduction, for two reasons:

* it needs `n + 1` oracle answers, not one;
* step 3 needs factorials of input-dependent size and Gaussian elimination of an input-dependent
  system, which no fixed `PostTerm` can do.

Packing the `n + 1` instances into one does not help either. All of them have to share the single
fact `α = μ`, and `ξ^R` is capped at 1 by the repair `{μ}`. So the components combine by an OR,
not a sum, and their Shapley values do not add up.

## Why I expect no other one-call reduction (sketch, not checked in Lean)

Take any instance with `N = |Dn|` and `m = N − 1`. Let `p_j` be the number of `j`-subsets
`X ⊆ Dn \ {α}` for which `α` is pivotal (`ξ^R(X ∪ {α}) − ξ^R(X) = 1`; the marginal contribution
is always 0 or 1). Then

`count = Σ_j j!·(m−j)!·p_j`.

This is true of every query `q`, not only the paper's. Two facts follow.

* **Every weight is huge.** `j!(m−j)!` is divisible by `⌈m/2⌉!`, so every oracle answer is a
  multiple of `⌈m/2⌉!`. It is also at most `N!`.
* **The unknown factor cannot be read off the answer's digits.** Write `count = W·Y` with
  `W = ⌈m/2⌉!`. Then `Y ≤ N!/W ≈ 2^N·N`, which is far smaller than `W`. So the instance cannot
  carry `W` in high-order digits next to the hard count (`count = W·(2^r + H)` with `2^r > W·H`
  is impossible). The same bound rules out all the size-based variants of this trick I tried:
  one pivotal size, several sizes with known weight ratios, and padding with null or
  always-pivotal players.

To recover a factorial-free `#P`-hard count from the answer, a `PostTerm` therefore seems to need
to compute factorials of polynomial size, such as `j!(m−j)!` or `⌈m/2⌉!`. Binomial coefficients
*can* be written as `PostTerm`s, via `x^y = (2^{z(y+1)} / (2^z − x)) mod 2^z`. But every known
arithmetic term for `n!` goes through intermediate values with exponentially many bits, which
`pow2` of a polynomial term does not allow. I do not know whether `n!` is expressible with
polynomially many bits.

There is a second way out: take a `#P`-hard source in the library whose count already carries
these factorial weights. Its permutation counts (`#HamCircuit`, `#CycleCover`) depend on which
elements are adjacent in the permutation. The Shapley count above only depends on the set of
facts before `α`. I found no way to match the two. This is evidence, not a proof that
`MainStatement` is false.

## What would unblock it

Either of these:

* **A Turing-type hardness notion for counting problems in the library.** It would allow
  polynomially many first-order-defined oracle queries and polynomial-time post-processing (for
  instance a digit-definable, FP-style combination). `MainStatement` would then be stated with it,
  and the paper's interpolation proof could be formalized. The library's `ROADMAP.md` lists
  oracle classes as blocked on machine models.
* **A `PostTerm` (or a library lemma) computing `n!`** for a polynomial term `n`, together with a
  one-call reduction that avoids the linear system. I could not find such a reduction.

Even with the reduction in hand, the formalization would still be large. It would need a
first-order interpretation producing the binary-number encoding of `Spec.lean` (fact, number and
position sorts; `bit`, `rel`, `arg`), a proof that its output satisfies `Spec.wfSentence`, and a
computation of `Spec.readCount` on that output.
