# Report: `theorem main : MainStatement` was not proved

`Proof.lean` is unchanged and still contains its `sorry`, so `scripts/check.sh` does not
pass. This report explains why I stopped.

## What blocks the proof: the library lacks something

The blocker is that **the library lacks something**: it has no counting reduction that may
call the oracle more than once (a polynomial-time Turing reduction). The paper's proof
needs one at every step.

I do not claim that `MainStatement` is false. I also do not claim that the paper's result,
or its proof, is wrong. As formalized, `MainStatement` is a strictly stronger statement
than the paper's result, and I found no proof of the stronger statement.

## The statement asks for hardness under one-call reductions

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
```

`CountingClass.OneCallHard` (`DescriptiveComplexity/Counting/Reduction.lean`) asks that every
`#P` problem reduce to the target by a `OneCallReduction`. Such a reduction has two parts:

- **One oracle call**, at one instance defined by a relativized ordered first-order
  interpretation.
- **A fixed post-processing `PostTerm`** applied to the answer. A `PostTerm` is built from
  the answer, definable cardinalities, `2 ^ (polynomial term)`, `+`, `*`, truncated `-`, `/`
  and `%`.

The library's own documentation (`Counting/Class.lean`, `Counting/Reduction.lean`) calls
this a metric (1-Turing) reduction. It has no notion of a reduction that makes polynomially
many calls and combines their answers by a polynomial-time computation, such as solving a
linear system. `grep` finds no such notion in `Counting/` or in `ROADMAP.md`.

## The paper's proof makes many oracle calls

The paper proves Corollary 7.2 as "Theorem 7.1 + the hardness results of the previous
sections" (full version, §7.1). For a CQ that is not all-hierarchical, that hardness is
Theorem 3.3. The chain is:

1. **Theorem 3.3** (§3.1) takes a constant value function `τ ≡ c`. It uses
   `Shapley(f, A) = α({{c}}) · Shapley(f, Q_bool)` (Proposition 3.2), and the paper itself
   calls this "a Turing reduction … via division by `α({{c}})`". Its base is the
   `FP^#P`-hardness of `Shapley(f, Q_bool)` for Boolean CQs without self-joins that are not
   hierarchical. This is Livshits et al. [40] (Theorem 3.1 here, together with their Boolean
   result).
   - That result is proved by polynomial interpolation. One builds polynomially many
     databases `D_0, …, D_m`, padding the instance with `r` extra facts. One gets one
     Shapley value per database, and solves a full-rank linear system for the counts `Z_j`
     of pivotal subsets of each size `j`.
   - The paper uses the same technique in its own proofs: Lemma D.2 (Equation (9), the
     Kronecker product `M ⊗ N` of a factorial Hankel matrix and the Hilbert matrix) and
     Lemma E.2 (Equation (10), the matrix `M′_{r′,j′} = (r′+j′−1)!`).
2. **Theorem 7.1** (Appendix F) carries hardness from `α ∘ γ ∘ τ^id_i ∘ Q` (here
   `γ ≡ c`) to `α ∘ τ^id_i ∘ Q`. It uses two calls:
   `Shapley(f, A₁)(D) = Shapley(π(f), A₂)(π(D)) − Shapley(f, A₂)(D)`.

The two calls of Theorem 7.1 are not the problem. In the constant case one can map the
`i`-th head variable directly to a constant, so they can be avoided. The problem is
step 1: the base hardness rests on interpolation over many oracle answers. A fixed
`PostTerm` applied to a single answer cannot express it.

## What I tried towards a one-call reduction, and where it stopped

This part is a sketch. None of it was checked in Lean.

Any one-call proof must, in particular, show that the Boolean Shapley value of
`q_RST() ← R(x), S(x,y), T(y)` is hard with one call. The reason is that the `i`-th head
variable may lie outside every non-hierarchical pair, e.g. `Q(w) ← R(x), S(x,y), T(y), U(w)`.
The game is then essentially Boolean.

For a Boolean game, `n! · Shapley(f) = Σ_k k!(n−1−k)! · N_k`, where `N_k` is the number of
pivotal subsets of size `k`. Equivalently, `Shapley(f) = ∫₀¹ g(p) dp`, where `g(p)` is the
probability that `f` is pivotal when each other player is present independently with
probability `p`. The `#P`-hard sources the library provides as one-call hard (#PP2DNF,
#BIS, `PossibleWorlds h0`, …) count subsets without size weights; that is, they ask for
`g(1/2)`.

I looked at these ways of recovering `g(1/2)` from a single answer:

- **Scale separation.** Endogenous facts carrying values `2^{Lj}` under `Max` put several
  "channels" into one Shapley value. For example, channel `j` gives the moment
  `∫ g(p) · p(1−p)^{m−j} dp`.
- **Digit extraction.** `/` and `%` by powers of two could then read the channels off.

Two obstacles remain:

1. **The linear algebra.** Turning the moments into `g(1/2)` takes a linear combination
   with `n`-dependent rational coefficients over `n` terms. A fixed `PostTerm` can express
   such a combination only by a packed big-number multiplication. That needs the
   coefficient vector itself as a number built from `2^{poly}`, `+`, `*`, `/`, `%`, and I
   found no way to produce it.
2. **Decoding the answer.** `Spec.problem` returns
   `encodeRat v = Nat.pair (encodeInt v.num) v.den`, with `v` in lowest terms.
   - Unpairing needs an integer square root, which `PostTerm` does not provide.
   - The reduced denominator is `n!/gcd(…)`. It is unknown to the post-term and is not
     first-order definable as bits, so it cannot be cleared.
   - A one-call reduction would therefore have to force the Shapley value into a special
     form (known denominator, known large offset) before any digit extraction. I found no
     construction that does this for Boolean `q_RST`.

I know of no published one-call (metric) `#P`-hardness proof for the Shapley value of
non-hierarchical CQs.

Even with such a reduction, the formalization would still need all of the following:

- a first-order interpretation producing `Spec`'s binary encoding of facts and rational
  constants, satisfying `wfSentence`;
- the generic embedding of `q_RST` into an arbitrary self-join-free, non-all-hierarchical
  `Q`, including constants in its atoms and every position of the `i`-th head variable;
- the Shapley sum, for each of `Min`, `Max`, `Avg` and `Qnt_q`.

Without the mathematical reduction, I stopped before starting this work.

## What would unblock the proof

Either of these would do:

- **A multi-call counting reduction in the library**, with closure of hardness under it.
  An example is a polynomial-time Turing reduction whose post-processing may combine the
  answers of polynomially many interpreted instances. With it, the paper's
  interpolation-based proof could be followed.
- **A new one-call hardness proof** for the Boolean Shapley value of `q_RST`, which would
  be a new result, beyond the paper and the work it cites.
