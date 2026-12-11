# REPORT: `MainStatement` (Corollary 4.7(1), first sentence) was not proved

**What blocks the proof: the library lacks something.** It has no NEXP-hard or coNEXP-hard
problem, and nothing that could be used to build one. That means no Cook–Levin-style theorem
for exponential time (succinct or exponential tableaux), no exponential tiling problem, and
no product-homomorphism problem. The paper also leaves its proof to an external source:
Corollary 4.7(1) is said to "follow immediately" from Theorem 4.4 and the complexity results
of [CDFL23] for most-specific fitting CQs. Those results in turn rest on the NEXP-hardness of
the product homomorphism problem (Willard 2010; ten Cate–Dalmau 2015), which is proved from
exponential tilings and Turing machines. None of this is in cslib-frontier, Mathlib or CSLib.

I do **not** claim that `MainStatement` is false, or that the paper is wrong. My (unchecked)
analysis below suggests the formal statement is true. `Proof.lean` is left unchanged, so it
still has its `sorry` and `scripts/check.sh` does not pass.

## What I checked in the library

* `Cslib.Complexity.NEXP` is in `Classes/EXP.lean`. Its only completeness-type results are for
  deterministic classes: `BoundedHalting.polyTimeComplete_E` and `polyTimeComplete_EXP`
  (`Problems/BoundedHalting.lean`). No declaration in `CslibFrontier/` or
  `CslibFrontierResults/` states `PolyTimeHard` or `PolyTimeComplete` for `NEXP`, `NE` or
  `coNEXP` (grep over the whole source tree).
* The NP-complete problems (Cook–Levin and the rest) are proved with polynomial-size tableaux.
  An exponential-time computation has an exponential tableau, so it cannot be written out by a
  polynomial-time reduction. Proving hardness needs a *succinct* encoding: in this case,
  products of polynomially many small structures whose product is an exponential grid. The
  library has nothing like that.
* For membership there is some usable infrastructure:
  * the padding lemmas in `Classes/Padding.lean` (`preimage_pad_mem_NEXP`, …), which turn an NP
    verifier on exponentially padded inputs into NEXP membership;
  * the `polytime` / `fun_prop` automation.

## Why the formal statement appears to be true (sketch, not checked in Lean)

Let `P` be the direct product of the positive examples together with the canonical example
`e_q` of the input query, and let `q_P` be its canonical CQ. Working directly from the
definitions in `Problem.lean`:

1. **Every fitting candidate lies above `q_P`.** If `q'` satisfies `GenCond`, it maps
   homomorphically into each positive example and into `e_q` (that is what `q ⊆ q'` means).
   So it maps into `P`, and therefore `q_P ⊆ q'`.
2. **Safety comes for free when anything fits.** If some safe `q'` fits, every head
   variable of `q'` lies in an atom. Its image in `P` is then in the active domain of `P`, so
   `q_P` is safe too. It is over the schema and has the right arity.
3. **A generalization exists iff `q_P` avoids the negatives.** If `q_P` fits the negative
   examples, then `q_P` satisfies `GenCond`. By 1, `q ⊆ q_P ⊆ q''` for every `q''` that
   satisfies `GenCond`, so `[[q]] ⊕ [[q_P]] ⊆ [[q]] ⊕ [[q'']]` and no `q''` has
   `q'' ≺^cod q_P`. Conversely, if some `q'` satisfies `GenCond`, then `q_P ⊆ q'`, so `q_P`
   also rejects the negative examples. Hence `IsYes x` holds iff:
   * `x` is `WellFormed`;
   * the tuple of `P` lies in the active domain of `P`;
   * `P` has no homomorphism, preserving the tuple, into any negative example.
4. **Membership in coNEXP.** The complement of the condition in 3 can be decided by a
   nondeterministic machine in time `2^{poly(n)}`. `P` has at most `n^{n}` elements and facts.
   The machine guesses a negative example and a homomorphism from `P` into it.
5. **Hardness.** Theorem 4.4(2) uses the query `q⊥`, which is safe whenever the schema is
   nonempty. It reduces CQ fitting existence to this problem. Fitting existence is
   coNEXP-hard because the product homomorphism problem is NEXP-hard [Willard 2010; ten Cate
   and Dalmau 2015; CDFL23].

I found no mismatch between the formalization's choices and this argument. The choices
checked were:
* the schema restriction;
* candidates required to be safe;
* example tuples allowed outside the active domain;
* `k` not fixed;
* empty bodies.

## What a complete proof would need (none of it exists; I did not attempt it)

1. **The characterization in 3 (Theorem 4.4 / Corollary 4.5).** It needs list-based direct
   products of data examples and the homomorphism lemmas. This part is feasible.
2. **Membership.** This needs a polynomial-time verifier, in the library's TM model, that
   works on an exponentially padded instance. It would:
   * compute the product;
   * check that the guessed map is a homomorphism;
   * check well-formedness.

   Then the padding lemmas would be applied. This is substantial but within reach of the
   existing automation.
3. **Hardness. This is the blocking part.** It needs:
   * a generic reduction from every `NTIME(2^{n^k})` multitape nondeterministic machine
     (`Turing.MultiTapeNTM`, under an arbitrary encoding) to a NEXP-complete intermediate
     problem, such as exponential square tiling;
   * a proof that this intermediate problem reduces to the product homomorphism problem /
     fitting-CQ existence, following ten Cate–Dalmau;
   * the `q⊥` reduction to `IsYes`;
   * polynomial-time computability proofs for every map involved.

   The first item is an exponential-time analogue of Cook–Levin, which the library does not
   have. Its tiling proof alone requires encoding multitape machine runs in an exponentially
   large grid that is described succinctly. This is a separate, large formalization project,
   well beyond what could be built here.

Progress stopped at this analysis. No Lean files besides this report were added.
