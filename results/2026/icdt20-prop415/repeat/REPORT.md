# Report: `theorem main : MainStatement` (Proposition 4.15) was not proved

`Proof.lean` is unchanged: `main` is still `sorry`, so `scripts/check.sh` does not
pass. This report explains why I stopped.

## Verdict

**What blocks the proof: the library lacks something.** It has no way to express
the kind of hardness proof the paper uses. On top of that, I am **genuinely stuck**:
I could not find a reduction of the stronger kind that the formal statement asks
for.

I do **not** claim that `MainStatement` is false. Proving it false would mean
showing that some `#P` problem has no one-call reduction to `SVC^pdr_{q_{R¬ST}}`.
That is a lower bound no one knows how to prove. I also do not claim that the
paper's result is false: as far as I can tell, it holds for the hardness notion
the paper intends.

## Why the paper's proof cannot be transcribed

* `MainStatement` is `SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)`.
  So every `#P` problem must reduce to `SVC^pdr_{q_{R¬ST}}` by a `OneCallReduction`
  (`DescriptiveComplexity/Counting/Reduction.lean`). Such a reduction consists of:
  * **one** oracle call, on a first-order interpretation of the input;
  * then a **fixed** `PostTerm` (`Counting/Post.lean`). This is an arithmetic
    expression built from the oracle's answer, polynomially bounded definable
    cardinalities and `2^(poly)`, using only `+ * ∸ / %`.

  The library calls this a metric (1-Turing) reduction, and states that it is
  more restrictive than general Turing reductions.
* The paper's proof of Proposition 4.15 is a one-paragraph transfer. It says that
  for every `B ⊆ D_n`, `ξ^{dr,x}_{q_RST}(B) = ξ^{pdr}_{q_{R¬ST}}(B)` once `S` is
  replaced by its complement, and that the positive `S`-facts are null players.
  Therefore "we may carry out essentially the same reduction as in [15,
  Proposition 4.6]" (Livshits, Bertossi, Kimelfeld, Sebag, LMCS 2021).
* That cited reduction is an FP^#P-hardness proof, by a Turing reduction. As I
  recall it (the cited paper is not in `paper/`, so I could not check this), it
  builds about `n + 2` databases that differ in the number of added facts. It
  queries the Shapley value of each one, and solves the resulting non-singular
  linear system to recover the number of independent sets of a bipartite graph
  (equivalently, `#PP2DNF`). That takes polynomially many oracle calls followed
  by Gaussian elimination.
* The library has no notion of hardness under polynomially many oracle calls.
  `OneCallHard` is the only counting-hardness notion that `MainStatement` can use,
  and the interpolation step cannot be written as a single call followed by a
  fixed `PostTerm`.

## Why I could not find a one-call reduction

I tried to build a direct one-call reduction from a problem the library already
proves one-call `#P`-hard: `SharpBIS`, `SharpPP2DNF`, or the parsimoniously
complete threshold count `SharpIndependentSet`. The goal was to decode the oracle
answer by digit extraction, the way the library's other one-call reductions work
(`CountingAll.lean`, `CountingBipartite.lean`). Two obstacles stopped me. Both are
arguments, not Lean proofs.

1. **The oracle answer always carries factorial weights.** `Problem.count (D, α)`
   is `Σ_{S ⊆ D∖{α}} |S|!·(|D|−1−|S|)!·[α pivotal for S]`.

   By `Spec.hasSupport_iff`, `ξ^pdr` on subsets of `D` is a positive partitioned
   2-DNF. Its variables are the `R`- and `T`-facts, and its terms are the pairs
   `R(x), T(y)` with `S(x, y) ∉ D`. The `S`-facts are null players, and they only
   multiply the answer by `|D|!/m!`, where `m` is the number of `R`- and `T`-facts.

   For a gadget where `α = R(a₀)` has a single neighbour `T(b₀)`, attached to a
   bipartite graph `G` on `p` vertices, the oracle returns:

   `count = |D|!/(p+2)! · Σ_k I_k(G)·(k+1)!·(p−k)!`

   Here `I_k(G)` is the number of independent sets of size `k` in `G`. I checked
   this formula by brute force in Python on small instances. The script was a
   throwaway in `/tmp/scratch` and is not part of the deliverable.

   Recovering any count from this number needs factorials of the instance size,
   such as `|D|!/(p+2)!`. A `PostTerm` is a fixed-depth term over polynomially
   bounded definable counts and powers of two, and I found no way to express such
   factorials in it.

2. **Size classes separate only polynomially.**

   * The Shapley value can be written as
     `Sh = ∫₀¹ Pr_t[α pivotal] dt`, where each other fact is present independently
     with probability `t`.
   * For `q_{R¬ST}`, `α` is pivotal exactly when two things hold: some neighbour
     of `α` is present, and the present `R`/`T`-facts form an independent set of
     the bipartite "non-`S`" graph.
   * Every gadget available in this query is a twin copy, a pendant leaf or a
     disjoint component. Each one turns the weight of an independent set of size
     `k` into an integral `∫ q(t)^k (1−q(t))^{p−k} ψ(t) dt` for some polynomial
     gadget factor `ψ`.
   * Neighbouring size classes then differ in weight by a factor that is at most
     polynomial in the instance size (these are Beta-function ratios). The counts
     `I_k`, however, go up to `2^p`.

   So one answer cannot be read as base-`B` digits with polynomially sized `B`,
   which is what the library's pendant and stretch tricks do. Those tricks work
   because every subset there has weight 1, not a Shapley weight. Separating the
   size classes is exactly what the `n + 2` interpolation calls do in the paper's
   proof.

I also considered number-theoretic decodings and found none that a fixed
`PostTerm` can carry out. These were: reducing modulo `|D|` via Wilson's theorem,
which needs `|D|` to be prime; using Lucas's theorem with `|D| − 1 = 2^K − 1`;
and using 2-adic valuations. In each case the instance size cannot be forced by a
first-order interpretation, or the modulus is only polynomial in size.

## What would unblock it

There are two routes:

* **Library extension.** Add a hardness notion for reductions with polynomially
  many oracle calls (Turing / FP^#P), and state `MainStatement` with it. Then
  formalize the interpolation argument of [15, Prop. 4.6]: the non-singularity of
  the system, and its solution as part of the post-processing.
* **New mathematics.** Find a genuinely one-call (metric) reduction for Shapley
  values of partitioned positive 2-DNFs. I do not know of one in the literature,
  and the obstacles above suggest it is not routine.

## Files

* `Proof.lean`: unchanged, still `theorem main : MainStatement := by sorry`.
* Problem, Spec, their notes and the library were not modified.
