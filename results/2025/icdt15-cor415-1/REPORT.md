# REPORT: `MainStatement` (Corollary 4.15(1), ⪯^cod-specialization-existence is ExpTime-complete) was not proved

`Proof.lean` is unchanged (`main` is still `sorry`). `scripts/check.sh` prints
`CHECK FAILED: sorry is used`.

## Verdict

**The paper's proof has an error that I could not repair.** For the statement as
formalized, the paper has no valid membership proof. The authors themselves say the case
needed here is open. Separately, the library is missing everything needed to formalize
even the corrected Boolean result.

I do **not** claim that `MainStatement` is false. The authors "consider it likely" that
the result holds for unrestricted arity. Disproving either half would need a separation
(ExpTime-membership or ExpTime-hardness fails), and the library cannot state or prove
separations.

## 1. The published proof is wrong for queries of nonzero arity, and the formalization includes them

The published proof of Corollary 4.15(1) has two halves:

- **Membership.** Theorem 4.11 reduces ⪯^cod-specialization-existence to the existence
  of weakly most-general fitting CQs. That problem is ExpTime-complete by [CDFL23]. The
  reduction also uses the fact that fitting verification is in ExpTime.
- **Hardness.** The [CDFL23] hardness proof is transferred through Theorem 4.12.

The full version (`paper/full-version.txt`, footnote 2, around line 650) says:

> In the conference version of this article, the characterization was erroneously stated
> for CQs of unrestricted arity. Related to this, also Corollary 4.16 was stated in the
> conference version of queries of unrestricted arity.

The full version restricts the corollary to **Boolean** queries (its Corollary 4.16). It
ends with "We consider it likely that all complexities listed in Corollary 4.16 also hold
for queries of unrestricted arity. One way to show that would be to reuse and adapt the
(somewhat intricate) algorithms from [CDFL23]."

`Problem.lean` follows the published statement, as `Problem.NOTES.md` records: the
problem contains all arities k ≥ 0. The arity is also not fixed: it is part of the input.
The paper's complexity analyses assume a fixed arity k. So, for `MainStatement`:

- **ExpTime membership has no proof in the paper or in its full version.** The only
  argument given goes through Theorem 4.11, and that theorem is false for unary queries.
  The upper bound for unrestricted arity is an open question by the authors' own account.
  Repairing it would mean designing a new ExpTime algorithm, adapting the tree-automata
  algorithms of [CDFL23] to non-Boolean ⪯^cod-specializations. This would be new
  research, not a repair of a proof step.
- **Hardness** would carry over from the Boolean case, since Boolean instances form a
  subproblem. The full version argues the Boolean case by adapting [CDFL23, Thm D.14].

### Lean-checked counterexample to published Theorem 4.11 (full version, Example 4.13)

`Counterexample/Example413.lean` is checked with `lake env lean`. It uses only `propext`,
`Classical.choice` and `Quot.sound`. It is not imported by the build. It works with the
definitions of `Problem.lean` on the instance below.

- Schema: R binary, S unary.
- Query: `q(x) :- R(x,x)`.
- Positive examples: `E⁺ = {({R(a,a), S(a)}, a)}`.
- Negative examples: `E⁻ = {({R(a,a), S(b)}, a)}`.

What the file proves:

- `wellFormed`: the instance is a well-formed annotated CQ.
- `q_fits_pos` and `q_holds_neg`: q fits E⁺, and E'⁻ = E⁻.
- `fits_qS` and `qS_weaklyMostGeneral`: `qS(x) :- S(x)` fits E, and every unary CQ over
  the schema that contains qS is contained in qS. So qS is weakly most-general fitting.
- `q'_conj`: `q'(x) :- R(x,x), S(x)` is equivalent to q ∧ qS.
- `not_spec`: q' is **not** a ⪯^cod-specialization. The witness is
  `p(x) :- R(x,x), R(x,y), S(y)`, which satisfies `SpecCandidate` and `p ≺^cod_q q'`.

Published Theorem 4.11 (direction 2 ⇒ 1) would make q' a ⪯^cod-specialization, so that
theorem is false for unary queries. This does not refute Corollary 4.15(1) itself. It
shows that its published proof does not work for the formalized problem.

## 2. The library is missing what even the Boolean case would need

Suppose `MainStatement` were restricted to Boolean queries. A proof under the library's
definitions would still need all of the following.

**Membership.** The library defines EXPTIME as SO(LFP), i.e. PTIME read over an
exponential expansion. Membership would need a definability witness for the problem on
the binary word encoding of `Spec.lean`:

- parsing binary identifiers;
- CQ evaluation and fitting checks;
- the reduction of Theorem 4.12 (full version);
- the ExpTime decision procedure of [CDFL23] for the existence of weakly most-general
  fitting CQs. That procedure uses frontiers, the product of positive examples, and
  tree-automata emptiness.

The library has no tree automata, no CQ or homomorphism theory, and none of the
[CDFL23] results. All of it would have to be formalized from scratch, and [CDFL23] is
itself a long paper.

**Hardness.** The only ExpTime-complete problem in the library is `ATMAcceptSpace`
(`atmAcceptSpace_EXPTIME_complete`). Hardness would need two things:

- an FO reduction from it that implements the [CDFL23, Thm D.14] construction (the
  examples I₁…I_m and J built from an alternating linear-space machine), adapted to the
  Boolean case as in the full version;
- correctness proofs for both directions of that construction. The rejecting direction
  needs the auxiliary query p₀ of [CDFL23, Def. B.14] and the proof that every proper
  generalization maps to it.

Neither of these appears in the paper. It only cites [CDFL23] for them.

## What was done

- Read the published and full versions. Identified the arity restriction in the full
  version and the reason for it.
- Checked in Lean that the conference Theorem 4.11 fails on the counterexample above,
  using the definitions of `Problem.lean`.
- Ran `scripts/check.sh`. The build succeeds, and the check fails only because `main` is
  `sorry`.

No proof of `MainStatement` was attempted beyond this analysis. Its membership half has no
known argument for the formalized (unrestricted-arity) problem. Both halves, even for
Boolean queries, rest on external results that would each be a major formalization
project.
