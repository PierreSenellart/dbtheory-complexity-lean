# Report: Lemma 20 (knapsack game, Shapley value is FP^#P-hard) not proved

`Proof.lean` is unchanged. No `sorry` or axiom was added, and `scripts/check.sh` does not pass.

## What blocks the proof

**The library lacks something.** `MainStatement` asks for more than the paper proves, and the
library has no notion that matches the paper's argument.

* `MainStatement` is `SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)`. Every `#P`
  problem must reduce to the Shapley problem by a `OneCallReduction`:
  - **one** oracle call, at an instance built by a first-order interpretation;
  - followed by a fixed `PostTerm`, built from the oracle's answer, numerals, definable
    cardinalities (polynomially bounded), `2^(polynomial term)`, `+`, `*`, truncated `-`,
    `/` and `%`.
* The paper's proof (full version, Section C) is a **Turing reduction with ℓ+1 oracle calls**.
  From the counting-knapsack instance `I` it builds `I_0, …, I_ℓ` (`I_j` adds `j` items of
  weight `d+1`). It queries the Shapley value of the capacity player in each one. It then solves
  the `(ℓ+1)×(ℓ+1)` linear system with matrix `[(ℓ+j−k)!]` to get the counts `s_0, …, s_ℓ`.
* The library has no multi-call (Turing) reductions for counting problems, and no notion of
  FP^#P-hardness under them. `Counting/Reduction.lean` says explicitly that its one-call
  closure is not claimed to be FP^#P. Its post-terms also cannot compute factorials, solve a
  linear system, or take a variable number of oracle answers.

So the paper's proof cannot be written in the required form. I also could not find a one-call
reduction to replace it (see below).

I do **not** claim that `MainStatement` is false. Refuting it would mean showing that no one-call
reduction exists, a lower bound I have no means to prove. I also found no error in the paper's
proof:

* The capacity-player formula `(ℓ+1)!·Shapley(ℓ+1) = Σ_k k!(ℓ−k)!·s_k` checks out numerically.
* The matrix is invertible: reversing its columns gives the Hankel matrix `[(j+k)!]`, whose
  determinant is `∏ i!² ≠ 0`.

## Why a one-call reduction seems out of reach (sketch, not checked in Lean)

Let `p` be an item player and `N` the number of items, so there are `n = N+1` players. Then

  `count = Σ_{C ⊆ items∖{p}} w(|C|)·[C ∪ {cap} counts for p]`, with `w(k) = (k+1)!(N−1−k)!`.

For the capacity player the weights are `k!(N−k)!`, and the same argument applies.

1. **Every weight is huge but the total is not.** Each `w(k) ≥ N!/(N·2^(N−1))`, which is
   super-exponential in `N`. Yet `count ≤ (N−1)!·N(N+1)/2`. So `count / w(k)` is at most about
   `2^N·poly(N)`.
2. **The answer is always scaled by an unknown factorial.** A one-call reduction from `#SAT` or
   `#Knapsack` needs `σ = t(count)` for a fixed post-term `t`. Encoding `σ` (up to `2^ℓ`) needs
   coalitions of size about `ℓ`, so `σ` appears multiplied by a factor like `w(K)`. Neither
   `w(K)`, `(N−1)!` nor binomials such as `C(N−1, K)` can be produced by a post-term: its only
   large constants are `2^poly`.
3. **The usual tricks for reading off the scale all fail:**
   - *Fixing the coalition size.* Item weights shifted by `M`, target shifted by `K·M`, gives
     `count = w(K)·σ`. Dividing by `w(K)` still needs factorials.
   - *Paired items.* A twin per item, so every solution has size ℓ, gives
     `count = (ℓ+1)!·ℓ!·σ`. Same problem.
   - *Using the item player as a window.* Weight 1 for `p` turns the condition into the
     exact-sum condition of `#Knapsack`. The weights are still factorials.
   - *Adding a reference family of known size.* Reading the scale `F` from
     `count = F·(σ + Z₀)` by quotient and remainder by `2^m` needs `Z₀ > F·σ`. But `Z₀` is at
     most the number of coalitions, `≤ 2^N`, while `F ≥ N!/(N·2^(N−1))`. Each extra free choice
     costs new players, which multiplies `F` by about `N` per choice.
   - *Separating by divisibility.* `v₂(w(k)) = N − s₂(k+1) − s₂(N−1−k)` barely depends on
     `k`, so a remainder modulo `2^m` cannot isolate one family.
4. **Composition doesn't help.** Any chain of one-call reductions from a known one-call-hard
   problem collapses into a single one-call reduction to this problem, so it meets the same
   obstruction.

Whether a fixed `{+,−,×,÷,mod,2^poly}` term can compute `n!` or `C(2n,n)` is, as far as I know,
not settled. Known arithmetic-term formulas for them use exponentiation with a non-power-of-two
base, which `PostTerm` does not have. This is why the argument above is only a sketch.

## What was checked

The script `/tmp/lem20/check.py` (outside the project, run with `python3 -I`) checks
numerically:

* the paper's formula `scaledShapley(cap) = Σ_k k!(ℓ−k)!·s_k`, against a brute-force
  `scaledShapley` on 200 random instances;
* invertibility of the paper's matrix for `ℓ ≤ 8`;
* the bound `min_k w(k)·N·2^(N−1) ≥ N!` for `N < 40`.

None of this was checked in Lean.

## What would unblock it

Any of these would let the paper's proof go through:

* a Turing-style counting reduction in the library: polynomially many first-order-defined
  oracle calls, then polynomial-time post-processing, for example linear-system solving or
  digit-definable FP post-processing;
* a `PostTerm` rich enough to compute factorials and binomials;
* a target problem whose output is the reduced fraction or a normalized quantity, rather than
  `|(ℓ+1)!·Shapley|`.
