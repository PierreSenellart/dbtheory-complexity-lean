# Report: `MainStatement` (Theorem 4.1 (2)) was not proved

**Outcome.** `Proof.lean` is unchanged: `main` is still `sorry`, and `scripts/check.sh`
does not pass. I stopped because I am stuck. I do not claim that `MainStatement` is false.

**What blocks the proof.** The formal statement asks for more than the paper proves. The
paper's proof gives hardness under polynomial-time *Turing* reductions, with polynomially
many oracle calls. `MainStatement` asks for hardness under the library's *one-call*
reductions. So the paper's proof has a gap with respect to this statement, and I could not
fill it. A related cause is that **the library lacks** multi-call (Turing) counting
reductions. The paper's notion, FP^#P-hardness under Turing reductions, cannot be stated in
the library, and `SharpP.OneCallHard` is a strictly more demanding substitute.

Proving the statement would need a new one-call reduction to the Shapley value of a fact
for a non-hierarchical Boolean CQ. This reduction is not in the paper or in its cited
source. I could not find one, and I explain below why the obvious approaches fail.

## 1. What `MainStatement` requires

`MainStatement` says: for every case `c = (Q, α)`, there is a `q : Param` with
`caseOf q = c` such that

```
DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
```

holds. By `Counting/Reduction.lean`, every `#P` problem `D` must then have a
`OneCallReduction D ≤ᶜ[≤] target`. Such a reduction has three parts:

* one relativized ordered first-order interpretation, producing one instance;
* **one** oracle call on that instance;
* a fixed `PostTerm` applied to the oracle's answer.

A `PostTerm` is built from the answer, polynomial definable cardinalities, `2^poly`, `+`,
`*`, truncated `-`, `/` and `%`. Nothing else is allowed: no further oracle calls, no
loops, and no operations whose number depends on the instance.

The oracle's answer is `Problem.count q I`. On a valid instance this is
`encodeRat r = Nat.pair (encodeInt r.num) r.den`, where `r` is the Shapley value in
lowest terms.

## 2. The case that cannot be avoided: Boolean `Q`, where `τ` is a constant

Take `Q` to be the Boolean CQ `Q() ← R(x), S(x,y), T(y)` (this is `q_RST`). It has no
self-joins and is not hierarchical, so `(Q, α)` is a case for each `α`.

Here `Q.arity = 0`, so `τ : (Fin 0 → ℕ) → ℚ` has a one-point domain. Every admissible `τ`
is therefore a constant `c`. For `α = CDist`, `aggQuery` equals `1` when `Q(D) ≠ ∅` and `0`
otherwise. So `Problem.shapleyValue` is exactly `Shapley(f, Q_bool)`, and the choice of
`τ` gives no extra freedom at all.

`MainStatement` therefore implies this claim (call it (★)): computing
`encodeRat(Shapley(f, q_RST))` is one-call `#P`-hard, on the library's binary encoding of
databases. The same holds for every non-hierarchical Boolean `Q` without self-joins.

## 3. Why the paper's proof does not give (★)

The paper proves item (2) in Section 4 by citing Theorem 3.3 with a constant `τ`.
Theorem 3.3 relies on two things:

* Proposition 3.2: `Shapley(f, A) = α({{c}}) · Shapley(f, Q_bool)`;
* Theorem 3.1, which is Livshits et al., LMCS 2021, Thm 4.8. It says that the Shapley
  value of a non-hierarchical Boolean CQ without self-joins is FP^#P-complete.

The paper itself calls the step from Proposition 3.2 "a Turing reduction" (Section 3.1).
The cited hardness proof for `q_RST` is also a Turing reduction, as I recall it: it starts
from counting independent sets of a bipartite graph, builds polynomially many modified
databases, asks the oracle about each one, and solves a non-singular linear system.

This argument is sound for FP^#P-hardness under Turing reductions, which is the paper's
claim. It cannot become a `OneCallReduction`, for two reasons. It asks the oracle many
questions. And it solves a linear system whose size grows with the instance, which no
fixed `PostTerm` can do.

The full version only cites the Livshits et al. result and does not reproduce its proof. I
checked my description of it from memory, not against the source.

## 4. Why a one-call reduction is hard to find

There are two separate obstacles. Neither is settled; together they are why I stopped.

### (a) The Shapley value mixes all coalition sizes

For a Boolean game with `n` players,

```
Shapley(f) = Σ_k M_k / (n · C(n−1, k))
```

where `M_k` is the number of `k`-subsets for which `f` is pivotal. A one-call reduction
must recover a `#P`-hard number from this single weighted sum using a fixed arithmetic
term. The weights cannot be equalized:

* Adding null players leaves the Shapley value unchanged.
* Padding with required or forbidden players gives weights `(a+j)!(b+x−j)!/n!`. With
  polynomially many padding facts these are neither uniform nor spread out enough to
  read off each `M_k` as a separate digit.

### (b) The output encoding needs a square root and the reduced denominator

The answer is `z = Nat.pair(a, q)` with `a = encodeInt p` and `r = p/q` in lowest terms.
Unpairing `z` means computing `⌊√z⌋`, and `PostTerm` has no square root. I found only one
workaround: if `|r| < 1/2` and `q` is known exactly, then `a = z − q²`. (Knowing `q` to
within about `√q` is also enough.)

That requires knowing the *reduced* denominator. For a Boolean game, `r · n!` is an
integer and `q = n!/gcd(n!·r, n!)`. The gcd depends on the `#P`-hard data itself.

The small instances in §5 show this. They are all of the same shape, and their Shapley
values have denominators 15, 2, 60 and 30.

### What I tried

These approaches, none of which led to a working reduction:

* **Choosing `τ` freely.** For non-Boolean `Q`, `τ` could be chosen so the numbers are
  easier to read, for example by scaling by the factorial of a constant's bit length.
  The Boolean case of §2 rules this out.
* **Forcing pivotality at a single coalition size `k₀`.** `C(N, k)` can be computed by a
  `PostTerm`, by reading digits of `2^{M(T+1)} / (2^M − 2^L − 1)`. But this leaves the
  gcd problem of (b).
* **Harsanyi dividends.** The denominator divides `lcm(1, …, n)`, but that is not under
  control either.
* **Computing `√z` with a fixed term.** I tried binomial/Padé-type approximants evaluated
  through geometric-series digit tricks. They work only when the magnitude of `z` is
  already known to within a polynomial factor, and it is not.

None of this is a proof that (★) fails. It only explains why I could not establish it.

## 5. What was checked in Lean

* **Section 2.** The facts used there hold by definition in `Problem.lean`:
  `Fin 0 → ℕ` has a single element, and `AggFn.apply .cdist` of a multiset with at most
  one distinct element is `0` or `1`. I did not write separate Lean lemmas for them.
* **Shapley values of small instances.** I evaluated
  `Problem.shapley (aggQuery .cdist q_RST (fun _ => 1))` with `#eval`, in a scratch file
  outside the project (`/tmp/scratch/Ex.lean`). The instances have:
  * endogenous facts `R(u)`, `T(v)`, and `f = S(0,0)`;
  * exogenous facts `S`-edges, `R(0)` and `T(0)`.

  The values were `8/15`, `1/2`, `29/60` and `13/30`. The last one has `encodeRat` equal
  to `926`. This only illustrates obstacle (b).

Everything else in this report is a sketch, not a proof.

## 6. What would unblock it

Any one of these would let the work go ahead:

1. A one-call reduction from a `#P`-hard problem to the Shapley value of a fact for
   `q_RST`, with an output whose unpairing can be done by a fixed `PostTerm`. This is
   outside the paper.
2. A different `MainStatement`. One option is a library notion of polynomially-many-call
   (Turing) counting reductions. Another is an output encoding chosen so that the
   reduction does not have to unpair it, for example a separate problem for the numerator
   of `n! · Shapley`.

Even with (1), the formalization would be very large. It would include:

* an FO interpretation into `Language.shapleyDb`, writing constants in binary over
  positions, for an *arbitrary* non-all-hierarchical CQ without self-joins (any arities,
  constants in the body, repeated variables);
* a Lean proof of the Shapley identities;
* a Mathlib `TM2` machine witnessing `IsEfficientlyComputable` for the chosen `τ`.
