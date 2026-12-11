# Report: `MainStatement` (Proposition 7.3, claim on `q`) not proved

## Verdict

**What blocks the proof: the library lacks something.** It has no notion of #P-hardness under
polynomial-time Turing reductions that make several oracle calls. The paper's proof of
Proposition 7.3 (Proposition 60 of the full version) is such a reduction, so it cannot be
written in the library.

`MainStatement` uses `SharpP.OneCallHard`, which needs a **one-call** reduction. That is a
stronger claim than the paper proves. I have **not** shown that `MainStatement` is false. I also
could not find a one-call reduction to replace the paper's argument. As far as I can tell, whether
`MainStatement` holds is open.

`Proof.lean` is unchanged and still contains `sorry`. `scripts/check.sh` builds everything and then
stops with `CHECK FAILED: sorry is used`. No axiom was added, and no frozen file was changed.

## What `MainStatement` asks for

`MainStatement` says there is a query `q` such that
`SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))` holds. By
`DescriptiveComplexity/Counting/Reduction.lean`, this means: every `#P` problem `D` has a
reduction `D ≤ᶜ[≤] SVC_q^R` made of

* **one** relativized ordered first-order interpretation, which builds a single instance of
  `SVC_q^R`; and
* **one fixed `PostTerm`** applied to the oracle's single answer. A `PostTerm` is a fixed
  expression built from the oracle value, numerals, first-order definable cardinalities, `2^poly`,
  `+`, `*`, truncated `-`, `/` and `%`.

The library itself says this is Krentel's *metric* reduction, i.e. a polynomial-time 1-Turing
reduction.

## What the paper proves, and why its proof cannot be followed

The paper's notion of reduction is stated in §2 of the full version (lines 235–237 of
`full-version.txt`): "the standard notion of polynomial-time Turing reductions … If the algorithm
makes only a single call to the Ψ2 oracle we call it a 1-Turing reduction". Proposition 60 claims
#P-hardness under the general, many-call notion, and its proof uses many calls:

1. From an input `D_in` with `n` endogenous facts, it builds `n + 1` partitioned databases
   `D_0, …, D_n`. Each `D_i` adds `μ = P(c)` and `i` facts `S(c₀, c_k)`. It asks the `SVC_{q0}^R`
   oracle for `Sh(μ)` on **every** `D_i`.
2. Writing `Y = (Sh_0 … Sh_n)` and `X = (fgmc_0 … fgmc_n)`, it gets `Y = A·X`, where
   `A_{ij} = j!(n+i−j)!/(n+i+1)!`. It then **inverts the `(n+1)×(n+1)` matrix `A`** (invertible
   by [Bac02]) to recover `X`, which gives `FGMC_{q1} ≤_P SVC_{q0}^R`.
3. Hardness of `FGMC_{q1}` (equivalently of `SVC^dr_{q1}`) is imported from
   [LBKS21, Proposition 4.6]. That result is also proved by interpolation, i.e. by many calls.

A one-call reduction can do neither step: it makes one oracle call, and its post-processing is a
single fixed arithmetic term, not a linear-system solver of growing size. The library has no
multi-call or Turing reductions for counting problems, and no interpolation or linear-algebra
post-processing. I searched for `Turing`, `interpolat`, `Vandermonde` and multi-call variants and
found nothing besides `OneCallReduction`, the parsimonious reductions and the subtractive (two-call,
difference) reductions. It also has no #P-hardness result for `FGMC` or for drastic-measure Shapley
values that could stand in for step 3.

## What I tried towards a one-call proof, and where it stopped

These are paper arguments only; none was checked in Lean.

* **Use one `D_i` only.** One call returns one linear form `Σ_j j!(n+i−j)! · fgmc_j` in the
  `n + 1` unknowns. I found no way to extract a #P-hard quantity (such as `Σ_j fgmc_j`) from that
  one value with a fixed `PostTerm`.
* **Combine the `D_i` into one database.** This fails for a structural reason. When `q` is
  connected, `ξ^R` is additive over parts of the database that share no constant, so `Sh(α)` only
  sees α's own part and the other parts behave as null players. When `q` is disconnected,
  `ξ^R = min(ξ_{q_a}, ξ_{q_b})`, which does not separate the parts into distinct digits either.
* **A "fair coin" gadget that avoids interpolation.** Each variable of a #SAT-like source gets
  two facts, and the event is arranged so that a coalition counts only if it takes exactly one fact
  of each pair and the resulting assignment satisfies the formula. All such coalitions then have
  size `n`, and the oracle answer would be `Problem.count = (n!)² · #φ` (with `|Dn| = 2n + 1`).
  This approach is blocked by **normalisation**, and the block is general, not specific to this
  gadget:
  * `Problem.count = |Dn|! · Sh = Σ_B |B|!(|Dn|−1−|B|)! · Δ(B)`, so every family of coalitions
    contributes `|Dn|!` times a probability.
  * Recovering an integer count therefore means dividing by a number of factorial size, such as
    `(n!)²` or `|Dn|!`.
  * A `PostTerm` can express `x^y` for polynomial `y` (by reading digits of
    `⌊2^{c(y+1)} / (2^c − x)⌋`), and hence binomials `C(a, b)`. I found no `PostTerm` for `k!`
    with `k` a definable cardinality. The known arithmetic-term formulas for `n!` use intermediate
    values with exponentially many bits, which `pow2` (whose exponent must be a `PolyTerm`) does
    not allow.
  * Additive tricks (adding a family of known size so that the factorial can be read off in other
    digits) do not help. Every weight `j!(m−j)!` is `(n!)²` times a known rational, so the unknown
    factor multiplies everything.

  I also did not finish designing a fixed CQ whose `ξ^R` marginals realise this event exactly.

Even with a suitable one-call reduction, a large formalisation would remain. The interpretation
would have to output the binary encoding of `Spec` (fact, number and position sorts, bits written
along the positions, all 19 well-formedness conditions), and one would have to compute `xiR` and
the Shapley sum of `Problem.count` on the image. That part is laborious but not blocking. The
blocking point is the absence of a one-call reduction.

## What would unblock the proof

Any one of:

* a notion of #P-hardness under polynomial-time Turing reductions in the library: polynomially
  many first-order-defined oracle instances, with post-processing that can solve an `(n+1)×(n+1)`
  rational linear system. With it, a #P-hardness result for `FGMC_{q1}` / `SVC^dr_{q1}`
  ([LBKS21]) would also be needed, plus invertibility of the `(i+j)!` matrix ([Bac02]);
* a restatement of `MainStatement` with that weaker hardness notion, which matches what the
  paper proves;
* a new one-call argument. Per the analysis above, this would likely need a `PostTerm` that
  computes factorials of definable cardinalities, or a construction that avoids the `|Dn|!`
  normalisation of `Problem.count`. I could not supply either.
