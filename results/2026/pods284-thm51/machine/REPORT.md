# Report: `theorem main : MainStatement` was not proved

## Verdict

**Blocking reason: the library lacks something.** It has none of the #P-hardness results
that the paper's proof starts from, and none of the machinery that the paper's Turing
reductions need. Building all of that inside this project would be a large formalization
project, well beyond the scope of this task. I stopped after the assessment below. I did
**not** prove any part of the theorem in Lean. `Proof.lean` is unchanged and still contains
`sorry`, so `scripts/check.sh` does not pass.

I found no reason to think `MainStatement` is false. I also found no error in the paper's
proof that blocks it. I note one harmless off-by-one in Lemma D.3 below.

## What `MainStatement` requires

For every case `(Q, α)` we must exhibit a fixed part. That is a schema, together with a
value function `τ` that is localized and computable in polynomial time, given as an explicit
Mathlib `TM2` machine over `Option Bool` (`IsEfficientlyComputable`). For that fixed part,
every `#P` function, under any encoding, must be computable by a polynomial-time oracle
program. The oracle answers the bits of `ratCode (Shapley(f, α ∘ τ ∘ Q)[D])`.

The cases split three ways:

1. **`Q` is Boolean and non-hierarchical.** Example: `Q() ← R(x), S(x,y), T(y)`. Here
   `τ : (Fin 0 → ℤ) → ℚ` is forced to be constant, so `α ∘ τ ∘ Q` is `τ(()) · Q_bool`. The
   theorem then *is* the #P-hardness of the Shapley value for Boolean non-hierarchical
   self-join-free CQs (Livshits, Bertossi, Kimelfeld and Sebag, the paper's reference [40]).
   No choice of `τ` helps in this case.
2. **`Q` is non-Boolean and not all-hierarchical.** Following the paper (Prop. 3.2 and
   Thm. 3.3), take `τ ≡ 1`. Then `Avg` and `Qnt_q` of a non-empty bag of 1s are both 1, so
   `Shapley(f, A) = Shapley(f, Q_bool)`. `Q_bool` is non-hierarchical exactly when `Q` is not
   all-hierarchical, so this case reduces to case 1. That reduction is a sketch, not checked
   in Lean.
3. **`Q` is all-hierarchical but not q-hierarchical.** The paper first reduces to
   `Q_xyy(x) ← R(x,y), S(y)`, using a database transformation (Lemma 5.3 / D.1). Then:
   * **Avg:** Lemma D.3 reduces from #Set-Cover (Provan–Ball, reference [53]). It uses
     about `(n+1)(m+1)` oracle calls and inverts the Kronecker product of a Cauchy/Hilbert-type
     matrix and a factorial Hankel matrix.
   * **Qnt_q:** Lemma D.4 makes one call, but it reduces from the Shapley value of the
     set-cover game. That problem's #P-hardness (Gilad et al. 2024, reference [28]) is itself
     another interpolation reduction from #Set-Cover.

## What the library has, and what it lacks

I searched `CslibFrontier/` with grep over the problem, class and oracle directories.

* **#P-hard problems it does have.** `SharpSAT_sharpPHard` and `SharpThreeSAT_sharpPComplete`
  (parsimonious). `intPermanent_sharpPMetricHard`, `zeroOnePermanent_sharpPMetricComplete` and
  `bipartitePerfectMatchingCount_sharpPMetricComplete` (single-query "metric" reductions).
  Also the padded-relation search count.
* **#P-hard problems it lacks.** There is no hardness result for any problem the paper
  reduces from:
  * the Boolean non-hierarchical Shapley value, or its usual sources (#bipartite independent
    sets / #PP2DNF, uniform reliability);
  * #Set-Cover or #monotone-CNF;
  * #independent sets, #matchings;
  * the Shapley value of the set-cover game.

  The only "Shapley" in the library is the Monderer–Shapley potential-game material. That is
  unrelated. There is no Shapley value of cooperative games at all.
* **Chain needed to reach case 1 from the library.** The classical route is: permanent /
  perfect matchings → #all matchings (interpolation) → #independent sets → #bipartite
  independent sets (Provan–Ball, interpolation) → Shapley of RST (Livshits et al.,
  interpolation over databases of growing size). Each arrow is a Turing reduction with
  polynomially many oracle calls, followed by solving a linear system (Vandermonde-type)
  over ℚ.
* **Oracle-program infrastructure.** `ComputableInPolyTimeWithOracle` has these combinators:
  `preprocess`, `map`, `map_with`, `prod`, `comp`, `comp_with`, `of_query`, and
  `readBitsProgram` / `MetricReducible.computableInPolyTimeWithOracle`, which handle one
  metric query. There is no combinator for a polynomial-length family of queries. More
  importantly:
* **No polynomial-time linear algebra.** The library has polynomial-time rational arithmetic
  (`PolyTime/Rat.lean`) and binary matrix-entry access. It has no polynomial-time Gaussian
  elimination, Cramer's rule or interpolation, and no bit-size bounds for them. Every
  interpolation step above needs one of these, with a proof that the bit lengths stay
  polynomial.
* **`τ` efficiency (not a blocker, but extra work).** The library's bridge to Mathlib stack
  machines (`ComputableInPolyTime.exists_tm2ComputableInPolyTime`) produces machines whose
  input and output alphabets are `Bool`. `Problem.IsEfficientlyComputable` needs
  `Option Bool`, so that bridge cannot be used directly. For the simple `τ` needed (a
  constant, or `τ_{>0}` / ReLU of one entry), a hand-written `TM2` machine with an explicit
  step count is feasible. Note that it must also empty its input stack to reach `haltList`.

## Can the multi-query interpolation be avoided?

The cheapest route would be single-query (metric) reductions from #SAT or the permanent,
which the library does support. I checked whether this works and it does not, at least in
case 1. These are sketches, not checked in Lean:

* **Extra schema relations don't give new equations.** Facts of relations outside `Q` are
  null players. Adding them leaves the Shapley value of `f` unchanged, so they cannot supply
  the extra equations interpolation needs.
* **A single value collapses the counts.** For a Boolean query,
  `n!·Shapley(f) = Σ_k k!(n−1−k)!·N_k`, where `N_k` is the number of size-`k` sets for which
  `f` is pivotal. Every term is at most `(n−1)!`, so one value doesn't separate the `N_k`
  like digits.
* **Padding is exponential.** Adding `L` facts that switch off pivotality separates the terms
  only if `L` is about `m·2^m`, which is exponential.
* **The pivotal family has the wrong shape for parity tricks.** It is an up-set generated by
  sets of size ≤ 2 intersected with a down-set. Such a family cannot force "exactly one of
  each variable pair", which a uniform-weight parsimonious encoding of #SAT would need.

So the Boolean case appears to need interpolation over several oracle calls, as in the
literature.

## The paper's proof

* As far as I checked, the proof is correct apart from a small off-by-one.
* **Off-by-one in Lemma D.3, Eq. (9).** When `f` is pivotal, the bag after adding `f` holds
  `i` covered elements, the `q+1` padding values and the value 1. So the denominator should
  be `i + q + 2`, not `i + q + 1`. The matrix `1/(q+i+2)` is still a Cauchy matrix and still
  invertible, so the argument is unaffected.
* **External results.** Item 2 rests on three hardness results that the paper cites but does
  not reprove: [40], [53] and [28]. A complete formal proof has to reprove all of them,
  together with their own sources, from the library's #SAT or permanent hardness.

## Rough size of a full proof

All of the following would be needed, beyond the statement files:

1. **Boolean CQs.** Shapley value theory for Boolean CQs, including the pivot-count formula.
   A reduction from a library-hard problem to Boolean Shapley of the RST pattern, through the
   interpolation chain above, with polynomial-time linear-system solving on multi-tape TMs
   and size bounds.
2. **Embedding into an arbitrary `Q`.** Embedding the RST / `Q_xyy` patterns into an
   arbitrary self-join-free, non-hierarchical (resp. non-q-hierarchical) `Q`. That means
   choosing the variables and atoms, building the databases, and proving that
   `Problem.CQ.answers` (via `varList` / `assignment`) gives the expected answers.
3. **Case 3 hardness.** The #Set-Cover hardness and the two case-3 reductions: the Kronecker
   / Hilbert / Hankel invertibility for Avg, and the set-cover game for Qnt.
4. **`τ` machine.** A hand-built `TM2` machine for `τ` with its time bound.
5. **Encodings and oracle programs.** Polynomial-time encoders for all constructed databases
   under `Spec.enc`, decoding of `ratCode` from the oracle bits, and oracle programs making
   polynomially many queries.

Each of 1–3 is a substantial formalization on its own; together they are well beyond the
scope of this task.
