# Report: Lemma 21 (Shapley value in the positive CNF game) — proof not completed

`Proof.lean` is unchanged: `theorem main : MainStatement` is still `sorry`, and
`scripts/check.sh` does not pass. I stopped because I could not find a proof.

## What blocks the proof

**The main block is that the library lacks something.** The paper shows FP^#P-hardness under
**polynomial-time Turing reductions**. That is its definition (full version, l. 159–161): "A
function F is FP^#P-hard if there is a polynomial-time Turing reduction from every function in
FP^#P to F". Its proof of Lemma 21 (full version, p. 25) is such a reduction. It makes **m + 1
oracle calls**, on the formulas ϕ̂₀, …, ϕ̂_m. It then **solves an (m+1)×(m+1) linear system**
whose coefficients are factorials (m + j − k)!·k!, and returns 2^m − Σ s̄_k. I found no error in
this argument, and I believe the paper's result holds as the paper states it.

The library has no notion of hardness under Turing reductions, or under any reduction with more
than one oracle call. Its strongest available notion is the one `MainStatement` uses,
`SharpP.OneCallHard`. It allows a single oracle call, at a first-order interpretation of the
input, followed by a *fixed* `PostTerm`. A `PostTerm` is built from the oracle answer, polynomially
bounded definable cardinalities, `2^(poly)`, `+`, `*`, truncated `-`, `/` and `%`. The library's own
documentation (`Counting/Reduction.lean`) says that the one-call closure of #P is not proved to be
FP^#P.

So `MainStatement` is **strictly stronger than what the paper proves**. The paper's proof cannot be
transcribed: it needs m + 1 calls, and the post-processing has to invert a matrix of factorials of
non-constant size.

I do **not** claim that `MainStatement` is false. I have no proof of that, and refuting it would
mean showing that no first-order interpretation plus fixed term works, which seems far out of
reach. I could not prove it either. The reasons are below.

## Why a one-call reduction seems out of reach (sketch, not checked in Lean)

I looked for a single-call reduction, from #SAT, #Monotone-2SAT, #AllVertexCovers or the
exact-size #VertexCover, into `Spec.problem.restrict Spec.wfSentence`. Every attempt failed on the
same obstacle.

1. **The oracle answer always carries factorial weights.** Take any target structure with N + 1
   players, of which p is the marked one. Its count is
   V = Σ_{C pivotal} |C|!·(N − |C|)! = (N+1)!·Pr_π[p pivotal].
   - "Pivotal" means C loses and C ∪ {p} wins.
   - The probability is over a uniformly random ordering π of the players.
   - Every term is at least ⌊N/2⌋!·⌈N/2⌉! ≈ N!/2^N.

   Recovering a #P count, such as the number of models, which has about N bits, therefore means
   dividing V by factorial-sized numbers that depend on N, such as (N+1)!, s!(N−s)! or sums of
   these.

2. **`PostTerm` does not seem able to produce such numbers.** Every intermediate value of a fixed
   `PostTerm` has polynomially many bits.
   - With the geometric-series trick, ⌊2^{t(N+1)}/(2^t − a)⌋ mod 2^t = a^N, it can produce a^N
     and binomial coefficients C(N, k).
   - The known arithmetic-term formulas for n! need exponents that are exponential, for example
     C(2^{n²}, n) or ⌊r^n / C(r, n)⌋ with r > (2n)^{n+1}. `pow2` only allows polynomial exponents.
   - I found no way to compute N! or s!(N−s)! for non-constant s. I did not prove that it is
     impossible.

3. **Getting the normalizer out of V itself fails on magnitudes.** One could try to split V into a
   "reference" part and an "information" part, as digits in a computable base M:
   V = R·M + I with I < M, then divide one part by the other.
   - This needs M > I ≥ ⌊N/2⌋!⌈N/2⌉!.
   - It also needs the reference part, a sum of factorial weights bounded by (N+1)!, to be an exact
     multiple of such an M.
   - Making every pivotal set the same size, so that V = s!(N−s)!·P, would only need the single
     normalizer s!(N−s)!. But positive CNFs of polynomial size cannot force exponentially many
     pivotal sets of exactly one size: "at most one of each pair" would need exponentially many
     clauses.
4. **Size separation (the library's pendant/digit trick) does not work directly either.**
   - With p's position uniform, the weights per pivotal-set size change only by polynomial factors,
     (N − s)/(s + 1) per element.
   - Blocks of b players with AND semantics, plus many "late" players added to every clause, do
     give exponential separation of the weights U_t. But the exact U_t are sums of about n·b
     factorial terms, which a fixed term would again have to compute.

**The paper's construction with a single call loses information.** Take j = 1 and m = 4, so V₁ =
Σ_k s̄_k·k!·(5−k)!. These two positive CNFs have the same scaled Shapley value 240 for the new
player, but different model counts:
- ϕ = X₃ ∧ (X₁ ∨ X₃ ∨ X₄): s̄ = (1,3,3,1,0), 8 models;
- ϕ' = (X₁ ∨ X₃) ∧ (X₂ ∨ X₄) ∧ (X₁ ∨ X₂ ∨ X₃): s̄ = (1,4,2,0,0), 9 models.

This was checked by exhaustive enumeration in Python (script in `/tmp/lem21chk/collide.py`, not in
Lean); it can also be checked by hand. No post-processing can recover the model count from that
one call, so a one-call proof would need a different gadget, not just a choice of j.

## What would unblock it

Either of these:
- the library gains hardness under polynomial-time Turing reductions (polynomially many calls,
  with post-processing able to solve the paper's factorial linear system). The paper's proof would
  then go through essentially as written: the clause extension ϕ ↦ ϕ̂_j is a simple first-order
  interpretation, and the identity
  scaled Shapley(ϕ̂_j) = Σ_k s̄_k·k!·(m+j−k)! follows from Equation (12);
- or someone finds a genuinely new one-call reduction. That would be a new result, not the paper's
  proof.
