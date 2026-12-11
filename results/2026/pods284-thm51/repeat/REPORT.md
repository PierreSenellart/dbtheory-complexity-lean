# Report: `MainStatement` (Theorem 5.1, item 2) was not proved

**Status.** `Proof.lean` is unchanged and still has its `sorry`. `scripts/check.sh` does
not pass. No Lean code was written toward the proof. The reasons are below.

**Category of the blocker: the library lacks something.** The paper's hardness proof uses
polynomial-time Turing reductions that make many oracle calls. The library has only one
hardness notion for counting functions beyond the parsimonious one: **one-call** reductions
(`SharpP.OneCallHard`, which `MainStatement` requires). It has no notion of a reduction that
makes several oracle calls and then solves a linear system. So the paper's argument cannot
be expressed, step by step, as a proof of `MainStatement`.

I do **not** claim that `MainStatement` is false. Nor do I claim that the paper's result is
false or that its proof is wrong. As far as I know, whether one-call hardness holds for these
problems is open. Proving it would need a new single-call reduction, which the paper does not
give. Even with such a reduction, formalizing it would be very large (see §3). Nothing in this
report was checked in Lean. Everything here is an analysis of the paper, the statement files
and the library.

## 1. What `MainStatement` asks for

`MainStatement` (Spec.lean, line 841) states the following. For every case `(Q, α)`, there is a
fixed part `q` (a schema, plus a localized, efficiently computable `τ`) such that
`(Spec.problem q).restrict (Spec.wfSentence q)` is `SharpP.OneCallHard`.

This means: every `#P` problem `D` must have a reduction `D ≤ᶜ[≤] …`
(`DescriptiveComplexity/Counting/Reduction.lean`) made of:

* **one** relativized, ordered first-order interpretation, which builds a single encoded
  Shapley instance; and
* a **fixed** `PostTerm` (`Counting/Post.lean`), which recovers the count of `D` from the
  oracle's one answer.

A `PostTerm` is built from the oracle's answer, FO-definable cardinalities, `2^poly`, `+`, `*`,
truncated `-`, `/` and `%`.

The library makes clear that this is all there is. In `DescriptiveComplexity.lean`
(around line 2350): "The one-call closure of `#P` is a logical counterpart of `FP^#P`, not given
that name since the equivalence is not proved." No module defines a reduction with several
oracle calls. `Counting/Subtractive.lean` allows two calls, but only as a difference of counts,
with nested solution sets.

## 2. Why the paper's proof does not fit this notion

The paper's proof of Thm 5.1(2) (full version, §3.1, §5.2 and App. D.2–D.3) has three parts.
Each one relies on hardness under Turing reductions with many calls.

1. **CQs that are not all-hierarchical** (Theorem 3.3, built on Theorem 3.1 = [40, Thm 4.8]).
   With a constant `τ ≡ c`, we have `Shapley(f, A) = α({{c}}) · Shapley(f, Q_bool)`. The
   hardness of the Shapley value for non-hierarchical Boolean CQs (Livshits, Bertossi,
   Kimelfeld, Sebag, LMCS 2021) is proved with polynomially many oracle calls. The calls are
   on instances with different numbers of added facts, followed by solving a linear system.

   Note that if `Q` is Boolean (empty head), then `τ : (Fin 0 → ℤ) → ℚ` is necessarily
   constant. In that case the formal problem *is* the Boolean-CQ Shapley problem, scaled by
   `c`. So this branch needs one-call hardness of that problem, which the literature does not
   provide.
2. **All-hierarchical but not q-hierarchical, `Avg`** (Lemma D.3, then Lemma 5.3 / D.1). The
   proof uses the `(n+1)(m+1)` databases `D_{q,r}`. It asks the oracle for every
   `Shapley_{q,r}(f, A)`. It then inverts the matrix `L = M ⊗ N` (a factorial Hankel matrix
   times the Hilbert matrix) to recover the numbers `Z_{i,j}`. This is intrinsically a
   reduction with many calls.
3. **All-hierarchical but not q-hierarchical, `Qnt_q`** (Lemma D.4). This reduction is
   parsimonious in form: there is one database per Set-Cover instance, and the Shapley values
   are equal. But it starts from Lemma D.5 ([28], Gilad, Grohe, Kimelfeld, Lindner, Standke,
   arXiv:2401.04606, Thm 6.3), the FP^#P-hardness of the Shapley value in the Set-Cover game.
   That result is again a Turing reduction (from #Set-Cover through several Shapley values).
   Nothing in the library or the paper gives a one-call version of it.

So none of the three branches yields one-call hardness from what the paper proves. Lemma 5.3
(D.1) and the Qnt construction of D.4 would survive as parsimonious reductions *between*
Shapley problems. But the starting point of every chain (Boolean-CQ Shapley, Set-Cover-game
Shapley, or the linear-system argument for `Avg`) is hard only under Turing reductions with
many calls.

## 3. Why I did not try a new one-call proof

To get `MainStatement` without the paper's argument, I would need a new theorem: Shapley value
computation is `#P`-hard under **one** oracle call. And it would have to hold for **every**
non-q-hierarchical self-join-free CQ, including Boolean non-hierarchical ones, where `τ` is
forced to be constant. As far as I know, this is not in the literature. The formal setting adds
further obstacles:

* **The oracle's answer is hard to decode.** The answer is
  `ratCode r = Nat.pair (intCode r.num) r.den`, with `r` **in lowest terms**. A `PostTerm` has
  no square root, so it cannot undo `Nat.pair` in general. Its result is a fixed term, not an
  algorithm. Decoding would only be possible if the instance were built so that `r.den` is
  known in advance. For example, an odd numerator over a known power of two, or an integer
  `2^K + c` with a small `c`; then `Nat.pair` can be undone with `2^poly`, `-` and `/`. The
  Shapley weights `|C|!(n−|C|−1)!/n!` and the `1/|Q(D)|` of `Avg` make it very hard to control
  the reduced denominator. The count being sought also enters it through a `gcd`.
* **The instance must be built by a first-order interpretation.** It must produce the binary
  encoding of `Spec` (`argBit(e, i, p)`, `relMark`, `hasArg`, …), including the bits of
  constants computed from the source instance (such as `j·b·(b−a) − ℓ` in Lemma D.4). These
  bits must be defined in FO over an order.
* **Correctness must be proved against the formal definitions.** This means `Problem.shapley`
  (a sum over `Finset.powerset`), `CQ.answers` (enumeration of the assignments of `varList`),
  `Agg.eval` (including `Multiset.sort` for `Qnt`), and `Spec.decodeTable`. In addition, the
  generic embedding of Lemma 5.3 / D.1, and its counterpart for non-all-hierarchical CQs, must
  be formalized for *arbitrary* `Q`. One must also exhibit, for each case, a Mathlib
  `TM2ComputableAux` machine that computes the chosen `τ` in polynomial time
  (`tau_efficient`).

Each of these is a large formalization on its own. Without the new mathematics of the first
point (a one-call reduction to start from), there is nothing to formalize them against.

## 4. What would unblock the proof

Either of the following:

* **A many-call notion in the library.** For example, a reduction that asks the oracle at
  polynomially many FO-defined instances (indexed by tuples of the input) and combines the
  answers by polynomial-time arithmetic, including solving a linear system with rational
  entries. `MainStatement` would then be restated with it. The paper's proof could then be
  followed, although it would still be a very large formalization.
* **A one-call (metric) reduction from a `#P`-complete problem** to Shapley values of Boolean
  non-hierarchical CQs and of `α ∘ τ ∘ Q_xyy`, with a denominator that can be controlled. This
  would be a new research result, not a formalization of the paper.
