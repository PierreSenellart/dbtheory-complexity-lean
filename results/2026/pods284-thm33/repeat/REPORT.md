# Report: `theorem main : MainStatement` was not proved

`Proof.lean` is unchanged, and `scripts/check.sh` does not print CHECK PASSED.

## What blocks the proof

**Main blocker: the library lacks something.** It has no notion of hardness under
Turing (multi-call) reductions, i.e., no FP^#P-hardness. The paper's proof is a
Turing reduction. `MainStatement` asks for more: hardness under the library's
*one-call* reductions. The paper's argument cannot be carried out against that
statement, and I could not find a replacement argument. I do **not** claim that
`MainStatement` is false. I have no counterexample, and whether it holds is open
as far as I can tell.

### 1. What `MainStatement` requires

`MainStatement` is

    ∀ q, SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))

`CountingClass.OneCallHard` (`DescriptiveComplexity/Counting/Reduction.lean`)
means: every `#P` problem reduces to the target by a `OneCallReduction`. Such a
reduction is one relativized, ordered first-order interpretation (a single oracle
question), followed by a fixed `PostTerm`. A `PostTerm` is built from:

* the oracle's answer;
* numerals and polynomial, first-order-definable cardinalities;
* `2^p` with `p` a polynomial term;
* `+`, `*`, truncated `-`, `/`, `%`.

The library's documentation says this explicitly. The one-call closure of `#P` is
only a "logical counterpart" of FP^#P, and it is not identified with FP^#P.

### 2. What the paper proves, and how

Theorem 3.3 claims FP^#P-completeness (only hardness is argued). The proof
(full version, Section 3.1 and Appendix B) has two steps:

* **Proposition 3.2:** `Shapley(f, A) = α({{c}}) · Shapley(f, Q_bool)`. The paper
  says this "immediately yields a **Turing reduction** from computing
  `Shapley(f, Q_bool)` to computing `Shapley(f, A)` via division by `α({{c}})`"
  (full-version.txt, l. 399).
* **Hardness of `Shapley(f, Q_bool)`** for a self-join-free, non-hierarchical
  Boolean CQ (if `Q` is not all-hierarchical, then `Q_bool` is not
  ∃-hierarchical). This is cited from Livshits et al. [40] (Theorem 3.1 of the
  paper) and not reproved. As I recall [40], the proof there is a Turing
  reduction: it queries the Shapley oracle on polynomially many modified
  databases and solves a nonsingular linear system. The paper uses the same style
  for its own hardness proofs, e.g., "Solving the linear system. Suppose that we
  have an oracle for computing each Shapley_{q,r}(f, A) …" (l. 1650). The PDF of
  [40] is not in `paper/`, so this description of [40] is from memory and was not
  checked against it.

Neither step yields a single-oracle-call reduction with a fixed arithmetic
post-processing. The library has neither the hardness result of [40] nor
multi-call reductions.

### 3. Why a one-call reduction is not just a re-packaging (sketch, not checked in Lean)

For any valid instance with `n = |Dⁿ|` endogenous facts, the problem's number is

    count = Σ_{C ⊆ Dⁿ∖{f}, f pivotal for C} |C|! (n−1−|C|)!
          = (n−1)! · Σ_k N_k / C(n−1, k),

where `N_k` is the number of size-`k` coalitions for which `f` is pivotal. So the
oracle's answer is always `(n−1)!` times a rational number in `[0, n]`.
Consequences:

* Adding endogenous null players leaves the Shapley value unchanged and only
  multiplies `count` by `(n+m)!/n!`. Padding gains no information.
* Suppose an instance encodes a #P-hard number `H` in the pivotal coalitions,
  e.g., all pivotal coalitions have one size `s`, so that `count = s!(n−1−s)!·H`.
  To recover `H`, the post-processing term must in effect divide out a
  factorial-sized factor such as `s!(n−1−s)!` or `(n−1)!`. A short calculation
  shows that this factor cannot be separated from the hard part by digit
  extraction. Every weight `k!(n−1−k)!` is at least `⌊(n−1)/2⌋!²`, while the hard
  part of `Σ_k N_k / C(n−1,k)` is at least about `2^{−n}`. No choice of known
  "padding" layers makes the factor readable with `/` and `%`.
* `PostTerm`s can compute binomial coefficients `C(a, b)` and powers `y^e` for
  polynomial `e` (as `⌊2^{Ke}/(2^K − y)⌋ mod 2^K`). I know of no fixed `PostTerm`
  that computes `m!`. The arithmetic terms for `m!` that I know of (via
  `⌊r^m / C(r, m)⌋` with `r ≈ 2^{2m²}`) go through intermediate numbers such as
  `(2^s+1)^r`, which have exponentially many bits. They would need a `2^p` with
  `p` not a polynomial term, and `PostTerm` does not allow that.

So a proof of `MainStatement` would need a genuinely new one-call reduction for
every self-join-free, non-all-hierarchical `Q`. That reduction is not in the
paper or in [40], and it would also have to solve the factorial-decoding problem
above. This is an obstacle argued informally, not an impossibility proof. Ruling
out every one-call reduction would need complexity-theoretic lower bounds that I
do not have.

Even with such a reduction, the formalization would be large. It would need a
first-order interpretation from a library #P-hard problem (e.g. #PP2DNF or #BIS)
into `Spec.L q` for an arbitrary self-join-free, non-all-hierarchical CQ. That CQ
may have constants, head variables, several connected components, and extra
schema relations. A correctness proof would then have to relate `Spec.countOn`
to the source count.

## What was tried

* Read `Problem.lean`, `Spec.lean`, their notes, the library's
  `Counting/Reduction.lean` and `Counting/Post.lean`, and the list of one-call
  #P-hard problems in the library (#PP2DNF, #BIS, possible worlds of `h0`,
  permanent, …).
* Read the paper's proof of Theorem 3.3 (Prop. 3.2 plus the citation of [40]).
  It is a Turing reduction.
* Looked for one-call encodings. These included gadgets that turn the Shapley sum
  `∫₀¹ Pr_t[f pivotal] dt` into a hard quantity: twins, pendant gadgets,
  disjoint components that contribute factors `t^a (1−t)^b`. I also tried
  fixed-size pivotal families with digit extraction, and modular tricks (Wilson's
  theorem would need `n` prime, which is not first-order definable here). Each
  attempt runs into the factor `(n−1)!` discussed above.

## Summary

* **Blocker:** the library lacks Turing (multi-call) reductions / FP^#P-hardness,
  which is the notion the paper's proof establishes. `MainStatement` uses
  one-call reductions instead. That is strictly stronger than what the paper
  proves, and the paper's proof does not give it.
* **Status of `MainStatement`:** neither proved nor refuted. The obstacle in §3
  is an informal sketch, not checked in Lean.
