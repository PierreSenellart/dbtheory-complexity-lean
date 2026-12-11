# Report: Lemma 20 (knapsack-game Shapley values are FP^#P-hard), not proved

`Proof.lean` is unchanged: `main` is still `sorry` and `scripts/check.sh` does not pass.
I stopped before writing any Lean, because I found no argument that could prove
`MainStatement`.

## Verdict

**The main blocker is that the library lacks something.** The paper's reduction is a
Turing reduction. It makes ℓ+1 oracle calls and then solves a linear system. The library
has no multi-call counting reduction to express that. Its only reductions to counting
problems are one-call reductions, and their post-processing language (`PostTerm`) cannot
divide by a factorial. Every reduction to this problem needs such a division, the paper's
included. So there is no route to `MainStatement` by the paper's proof, or by any variant
of it that I could find.

A related question is whether **`MainStatement` is false as formalized**. It might be:
it is strictly stronger than what the paper claims, and I give an obstruction below.
But I have no proof that it is false, so I do not claim that. That part is a sketch.

I have no reason to think the paper's result or its proof is wrong. I did not check the
invertibility of the matrix, which the paper cites from [5].

## 1. What `MainStatement` asks, and what the paper proves

`MainStatement := SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)`. It requires
a reduction `D ≤ᶜ[≤] target` for every `#P` problem `D`
(`DescriptiveComplexity/Counting/Reduction.lean`). Such a reduction is:

* **one** oracle call, at a structure given by a relativized first-order interpretation;
  then
* a fixed `PostTerm` applied to the answer. A `PostTerm` (`Counting/Post.lean`) can use
  numerals, first-order definable cardinalities and their sums and products (all
  polynomially bounded), `2^(polynomial term)`, and `+ * ∸ / %`.

The paper's proof (full version, Section C) builds the instances `I_0, …, I_ℓ`, asks for
**ℓ+1 Shapley values**, and inverts an (ℓ+1)×(ℓ+1) matrix of factorials. That is
FP^#P-hardness under polynomial-time Turing reductions. The library's own docstring for
`Counting/Reduction.lean` says that one-call hardness is a stronger notion than that. A
grep of `Counting/` and `ROADMAP.md` found no multi-call or Turing reduction for counting
problems.

## 2. Why no one-call reduction comes out of the paper's method

For every instance and every requested player `p`, with `m = n − 1`:

  `count = |n!·Shapley(p)| = Σ_{C ⊆ P∖{p}, p pivotal for C} |C|!·(m−|C|)!`.

So the oracle's answer is always `X = Σ_s s!(m−s)!·Z_s`, where `Z_s` is the number of
size-`s` coalitions for which `p` is pivotal. To recover a `#P`-hard number `N` from `X`,
the post-processing has to divide out factorial weights. One example shows the problem
clearly.

**A one-call reduction in the usual (polynomial-time metric) sense.** It replaces the
paper's ℓ+1 calls. Start from #SubsetSum (`a_1..a_ℓ`, target `T`, which is the library's
`SharpKnapsack`). Build:

* items `x_i = B·4^i + a_i` and `y_i = B·4^i`, with `B > Σ a_i, T`;
* one extra item `p` of weight `1`;
* capacity `d = B·Σ_i 4^i + T`;
* request the Shapley value of `p`.

`p` is pivotal exactly for the coalitions whose items sum to `d`. Base-4 digits force
exactly one of `x_i`, `y_i` for each `i`, so these coalitions correspond one-to-one to the
subset-sum solutions, and all have size ℓ+1. Hence

  `X = (ℓ+1)!·ℓ!·N`.

I checked this identity by brute force on 30 random small instances, in a Python script,
not in Lean. Recovering `N` takes `N = X / ((ℓ+1)!·ℓ!)`. That is polynomial time, but it
is not a `PostTerm`: a `PostTerm` has a fixed size and its exponentials are powers of 2,
so it cannot compute `k!` for a `k` that depends on the instance.

**The usual workaround cannot work here either.** That workaround makes the oracle reveal
the unknown factor itself. For example, if `X = F·2^K + F·N` with `F·N < 2^K`, then
`N = (X % 2^K) / (X / 2^K)`. The following argument is a sketch, not checked in Lean:

* Every weight `s!(m−s)!` is divisible by `⌈m/2⌋!`, and therefore so is `X`. I checked
  the divisibility numerically for `m < 30`. The weights are also all at least
  `⌊m/2⌋!·⌈m/2⌉! ≈ m!/2^m`.
* `X ≤ Σ_s C(m,s)·s!(m−s)! = (m+1)!`.
* If the coalitions that carry `N` all have one size, the factor `F` is that size's
  weight. The available "room" is then `X/F ≤ (m+1)·C(m,s) ≤ (m+1)·2^m`, which is far
  smaller than `F`. So `2^K > F·N` cannot hold.
* More generally, the factor `F` has to absorb the odd part of `⌈m/2⌉!`, and the `N` part
  is at least `N·(m/2)!²`. Together these force `X ≫ (m+1)!`, a contradiction.

What this does **not** cover is designs where each source solution changes `X` by a
signed combination of weights of several sizes. The identity `(m−s)·F_{s+1} = (s+1)·F_s`
shows such combinations can cancel. I found no way to use this, but I have not ruled it
out.

## 3. Why I did not report "`MainStatement` is false"

Proving that no one-call reduction exists means proving that no first-order
interpretation followed by a fixed `PostTerm` can recover a `#P`-hard count from `X`.
That needs an unconditional lower bound on `PostTerm`s, of the form "no such term
computes `k!` or a comparable factor". I believe it is true, but I do not know a proof,
and arithmetic-term lower bounds of this kind are a research question in themselves. I
checked nothing about it in Lean.

## 4. What would unblock it

Either change would make the result provable, and the one-call construction in §2 then
gives a short proof outline:

* a multi-call (polynomial-time Turing) counting reduction in the library, so that the
  paper's proof can be followed; or
* a `PostTerm` constructor that can divide by `k!` for a polynomial term `k`. Factorials
  of polynomially bounded numbers are polynomial-time computable, so this keeps the
  "metric reduction" reading.

Even then, the formal proof would still be substantial. It needs a relativized
first-order interpretation from `binWeights` (the library's `SharpKnapsack`) into the
`knapsackGame` vocabulary that writes the binary numbers `B·4^i + a_i`. That means laying
out new bit positions for the base-4 digits and a padding block, ordering the players so
that `p` comes first and the capacity player last, and marking a one-element `chosen`
set. It also needs a correctness proof against `Spec.count`.
