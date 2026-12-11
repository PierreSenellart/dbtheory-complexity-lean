# Report: `theorem main : MainStatement` was not proved

## Outcome

`Proof.lean` is unchanged and still ends in `sorry`, so `scripts/check.sh` does not
print CHECK PASSED. I did not prove `MainStatement`, and I did not show it false.

**What blocks the proof:** the paper's proof has a gap, relative to the formal statement,
that I could not repair. The library also lacks something: a reduction notion with several
oracle calls. Both come from one mismatch, explained below.

* `MainStatement` asks for **one-call** `#P`-hardness:
  `SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))`.
* The paper proves FP^#P-hardness under **Turing reductions with polynomially many
  oracle calls**. The library cannot express that kind of reduction.

I found no one-call reduction. There is also a concrete obstacle to the natural way
of building one (Section 3). I am not claiming that `MainStatement` is false. Proving
it false would mean separating complexity notions, which is far out of reach. As far as I
know, whether it is true is open.

## 1. What `MainStatement` requires

A one-call reduction `D ≤ᶜ[≤] C` (`DescriptiveComplexity/Counting/Reduction.lean`)
has two parts:

* a relativized ordered first-order interpretation;
* one oracle query, whose answer is post-processed by a fixed `PostTerm`
  (`Counting/Post.lean`).

A `PostTerm` is built from:

* the oracle's answer;
* polynomials in first-order definable cardinalities;
* `2^p`, where `p` is such a polynomial;
* `+`, `*`, truncated `-`, `/` and `%`.

`OneCallHard C` means that every `#P`-definable counting problem reduces to `C` in this
way. Nothing in the library allows several oracle calls, or solving a linear system over
the answers of several calls. I searched for Turing-style counting reductions,
interpolation and factorials, and found none.

## 2. What the paper proves, and how

The paper derives Theorem 3.3 in two steps (full version, Section 3.1 and Appendix B):

* **Proposition 3.2.** `Shapley(f, A) = α({{c}}) · Shapley(f, Q_bool)`. This part is
  elementary and would formalize easily. It is essentially what `Problem.NOTES.md` uses
  to justify `count`.
* **Hardness of `Shapley(f, Q_bool)`.** `Q_bool` is a non-hierarchical self-join-free
  Boolean CQ. For this the paper cites Livshits, Bertossi, Kimelfeld and Sebag [40],
  and says (full version, line 399; published version, line 433) that Proposition 3.2
  "yields a **Turing** reduction".

The paper does not reproduce the hardness proof of [40]. As I recall it (it is not in
`paper/`, so I could not check it here), it runs as follows:

* It reduces counting the independent sets of a bipartite graph to Shapley values for
  `q_RST() ← R(x), S(x,y), T(y)`.
* It builds about `n + 2` databases, each with a different number of padding facts.
* It asks the oracle for the Shapley value on each one.
* It recovers the counts of independent sets of each size by solving a nonsingular
  linear system (interpolation).

That is a polynomial-time Turing reduction with polynomially many calls. Neither the
paper nor [40] gives a single-call reduction. So the paper's argument proves a weaker
statement than `MainStatement`. Even after formalizing all of it (Proposition 3.2,
the hardness for `q_RST` from [40], and the standard transfer from `q_RST` to any
non-hierarchical self-join-free CQ), I would only have Turing hardness. The library
cannot state that, and `MainStatement` does not ask for it.

## 3. Why a one-call reduction is not straightforward (sketch, not checked in Lean)

Let `n = |Dⁿ|`. In the formalization, the oracle's answer on a well-formed instance is:

    S = count = n! · Shapley(f, Q_bool)
      = Σ_{C ⊆ Dⁿ∖{f} pivotal} |C|! (n−1−|C|)!
      = (n−1)! · Σ_k f_k / binom(n−1, k)

Here `f_k` is the number of pivotal coalitions of size `k`. A coalition `C` is pivotal
when `Q_bool(C ∪ Dˣ)` is false and `Q_bool(C ∪ Dˣ ∪ {f})` is true. These are the
consequences for a single call:

1. **The answer carries a factor `(n−1)!` that the post-processing cannot remove.**
   * `R := S/(n−1)!` lies in `[0, n]`. Its denominator divides `lcm(1..n)/n`, which
     is only about `eⁿ`.
   * So to get any information out of `S` beyond its size, the post-processing must
     divide out the unknown factor `(n−1)!`, or something just as large, exactly.
   * `PostTerm`s can compute `x^y` when `y` is a polynomial term, using
     `⌊2^{M(y+1)}/(2^M − x)⌋ mod 2^M`. They can also compute binomial coefficients
     of polynomial-size arguments, using the expansion of `1/(1−x)^{k+1}`.
   * I found no `PostTerm` for `m!`. Every known closed form, such as
     `⌊Bᵐ / binom(B, m)⌋` with `B` of size about `m!`, needs a power whose exponent is
     exponentially large. A `PostTerm` cannot build that, because the exponent of
     `pow2` must be a polynomial term.
   * Separating digits does not help either. Because `R ≤ n`, no part of `S` is
     larger than the rest by a known factor that you could use to read `(n−1)!` off
     the answer.
2. **The weights depend on the coalition size, and pivotal families cannot have a
   single size.**
   * The pivotal family is a down-closed family (`¬Q_bool(C ∪ Dˣ)`) intersected with
     an up-closed family. The up-closed family is generated by sets of at most `|Q|`
     facts.
   * So if `C` is pivotal, some subset of `C` with at most `|Q|` facts is pivotal too,
     and every size in between appears. You cannot make all pivotal coalitions the
     same size, so that `S` would be one known weight times a `#P`-hard count.
   * Padding with null players (which leaves the Shapley value unchanged) or with
     "blocker" players (facts that can never be in a pivotal coalition) only changes the
     weights by polynomial factors. Reading the individual `f_k` would need weights
     separated by exponential factors, which takes exponential padding.

This is an argument about the obvious constructions, not a proof that none exists. It is
a sketch and was not checked in Lean.

## 4. What else would be needed even with a one-call reduction

None of the following is in the paper or the library:

* the hardness proof of [40] for `q_RST`;
* the reduction from `q_RST` to an arbitrary non-all-hierarchical self-join-free CQ.
  This reduction picks variables `x`, `y` and atoms `α_x`, `α_y`, `α_xy` that witness
  non-hierarchy, then fills the remaining atoms with fresh or exogenous facts;
* the identities for the Shapley count over pivotal coalitions.

All of these would have to be formalized from scratch, together with a first-order
interpretation into `Spec.L q` for an arbitrary `q`. The library's closest starting
point is `Examples/ProbabilisticQueries.lean`, which is model counting for
`h0 = R(x), S(x,y), T(y)` and one-call hard from #PP2DNF. Going from model counting to
the size-weighted Shapley count is exactly the step that, as far as I know, needs
interpolation over several calls.

## Summary

* **Gap:** the paper's proof, through [40], gives FP^#P-hardness under Turing
  reductions with polynomially many calls. `MainStatement` asks for one-call hardness,
  which that proof does not give. I could not repair this: I found no one-call
  reduction, and the factorial normalization `(n−1)!` (Section 3) is a concrete
  obstacle to the natural constructions.
* **Library:** it has no notion of hardness under several oracle calls, so the paper's
  actual argument cannot be stated or used.
* **Truth of `MainStatement`:** not refuted. It is unknown to me, and probably open.
