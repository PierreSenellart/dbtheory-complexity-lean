# REPORT: `MainStatement` (Corollary 5) was not proved

**Category: the library lacks something.** The paper's proof gets its
undecidability from Hilbert's 10th Problem. Neither the DescriptiveComplexity
library nor Mathlib has Hilbert's 10th Problem in any form. I do not believe
`MainStatement` is false, and I do not claim the paper is wrong. I have no
counterexample, and I did not check any falsity argument in Lean. `Proof.lean`
is unchanged and still contains `sorry`, so `scripts/check.sh` does not pass.

## What has to be proved

`MainStatement := coRE.Hard (Spec.wellFormed ⊓ Spec.problem)`. Here
`coRE = RE.compl`, and hardness is cofinal (`cofinalHard_iff`). So a proof
needs a first-order reduction (`≤ᶠᵒ`, `≤ᶠᵒ[≤]` or `≤ʳᶠᵒ[≤]`) from a problem the
library already knows to be co-RE-hard into the word encoding of `Spec`. The
target instances are pairs of CQ≠ written as words, with relation, variable and
constant names in binary. A computable many-one reduction is not enough.

The co-RE-hard problems in the library are the complements of its RE-hard
problems: `finsat_RE_hard`, `codehalt_RE_hard`, `halt_RE_hard` and
`pcp_RE_hard`. Their instances are FO sentences, `Nat.Partrec.Code` syntax
trees, Turing machines and PCP domino sets.

## The paper's proof and where it breaks

The paper (full version, §3, §8, §10 and Appendix D) proves Corollary 5 in
this order:

1. **Fact 46 (Hilbert's 10th Problem, in "≤" form).** Given polynomials
   `P_s`, `P_b` over ℕ, deciding whether `P_s(Ξ) ≤ P_b(Ξ)` for all valuations
   is undecidable. The paper cites this and does not prove it.
2. **Fact 38 (Appendix D).** An arithmetic massaging of Fact 46: coefficient
   conditions, and the forms `c·(1+P_s) ≤ 1+P_b` and `¢·Coef(M,P_s) ≤ Coef(M,P_b)`.
3. **Theorem 3 (§10, about 8 pages, plus Appendix E).** CQ-ization of `rep(P_s)`
   and `rep(P_b)`. It uses planets, marsification, "very good" structures and
   the trip sets `T₁` and `T₂^≤`. The result is that `2·β_s ≤nt∀ β_b` is
   undecidable for Boolean CQs.
4. **Corollary 5.** Add the gadgets `α_s` and `α_b`, with one inequality each.

Step 1 is the blocker:

* **The library** has no Diophantine or polynomial problem at all. A grep for
  `Dioph`, `Hilbert`, `Matiyasevich` and `tenth` in `DescriptiveComplexity/`,
  `lax/` and `ROADMAP.md` finds only one unrelated occurrence of the word
  "tenth" in a comment. Its only undecidable problems are FINSAT, CODEHALT,
  HALT and PCP, listed above.
* **Mathlib** has `Mathlib/NumberTheory/Dioph.lean`. It shows that some
  functions are Diophantine, exponentiation included (`Dioph.pow_dioph`, built
  on the Pell-equation machinery). It does **not** have the DPRM theorem, which
  says every r.e. set is Diophantine. So it does not have the undecidability of
  Hilbert's 10th Problem. `pow_dioph` is the hardest lemma inside DPRM. The rest
  (bounded universal quantifiers, and an arithmetization of `Nat.Partrec.Code`
  or of Turing machines) is still a large formalization, comparable to the
  stand-alone Isabelle/HOL DPRM development.

### Steps that would remain even with Hilbert's 10th Problem

Suppose a Lean proof that "`∀Ξ, P_s(Ξ) ≤ P_b(Ξ)`" is undecidable were
available. The library's notion of hardness would still need all of this:

* **H10 in FO-reduction form.** The proof needs a *first-order* reduction from
  CODEHALT, HALT, PCP or FINSAT to the complement of the polynomial-inequality
  problem, with polynomials presented as finite structures. That means the
  DPRM translation from programs to polynomials has to be written as an FO
  interpretation. Mere computability does not give this: the library's
  `orderedReduction_codehalt` trick only reduces *into* CODEHALT.
* **Theorem 3 (§10 and Appendix E), formalized in full.** This includes the
  counting arguments over homomorphisms (`Nat.card` of subtypes of
  `q.vars → D.dom`) for the CQ-ized queries, and the gadget argument of
  Corollary 5.
* **An FO interpretation that emits the queries.** It must write out the
  queries `γ_s` and `γ_b` as a `Spec` word over an ordered universe, with names
  in binary (`Spec.serName`). It must also come with a proof that the
  interpretation's output parses (`Spec.parse`) to the intended instance.

None of these is in the library either. Each is a large piece of work, but
Step 1 is a hard prerequisite.

## On the truth of the statement

As far as I can tell, the formalization in `Problem.lean` and `Spec.lean` is
faithful. Counting is over maps from `var(q)` to `dom`, there is no
non-triviality condition for `≤∀`, at most one inequality is allowed per
query, and malformed words are no-instances. The result is also proved
independently in the paper's reference [12]. I have no reason to think
`MainStatement` is false. This is a judgement from reading the definitions,
not something checked in Lean.

## What I did

* Read `Problem.lean`, `Spec.lean`, both NOTES files, the library's
  README/CONTRIBUTING, `RecursivelyEnumerable.lean`, `Hierarchy.lean`
  (`ComplexityClass.compl`) and the `Computability/` bridge files.
* Followed the paper's proof chain back to its source of undecidability
  (Fact 46 / Fact 37, both Hilbert's 10th Problem).
* Searched the library and the bundled Mathlib for any form of Hilbert's 10th
  Problem or of DPRM, and found none.

I stopped there. Writing a full DPRM formalization, then an FO-reduction
version of it, and then the §10 construction is far beyond completing
`Proof.lean` with auxiliary lemmas.
