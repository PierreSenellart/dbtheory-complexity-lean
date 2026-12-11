# Report: `MainStatement` (Corollary 4) not proved — the library lacks something

**Verdict.** The library (and Mathlib under it) is missing what the proof needs. Neither has
the undecidability of Hilbert's 10th problem (the DPRM theorem), and neither has any RE-hard
problem about polynomials or Diophantine equations. The paper's proof, and as far as I know
every known proof of this result, derives undecidability from Hilbert's 10th problem.
Building that foundation, plus the paper's reduction as first-order interpretations, is far
beyond what can be done here. I do **not** claim that `MainStatement` is false, nor that the
paper's result or proof is wrong (see "Is the statement plausibly true?" below).

`Proof.lean` is unchanged (it still contains `sorry`), and `scripts/check.sh` does not pass.

## What has to be proved

`MainStatement := coRE.Hard (Spec.wellFormed ⊓ Spec.problem)`. Here `coRE = RE.compl` is
built with `ComplexityClass.ofMem` (`Hierarchy.lean`), so `Hard` means cofinal hardness:
every problem `Q` with `Qᶜ` definable in `∃SO[new]` must reduce to
`wellFormed ⊓ problem` by a relativized ordered first-order reduction (`≤ʳᶠᵒ[≤]`).
Equivalently, the complement (non-containment) is RE-hard under FO reductions. The only
workable route is a chain of FO reductions starting from a problem the library already proves
RE-complete: FINSAT, CODEHALT, HALT or PCP (`DescriptiveComplexity/Computability/*`). In
practice that means the complement of one of these reduces to "(φ_s ∨ φ_s) ≤^nt_∀ φ_b".

## The paper's proof and its source of undecidability

From `paper/full-version.txt`:

* Corollary 4 is Theorem 3 with ε = 1, since `(φ_s ∨ φ_s) ➋ D = 2·(φ_s ➋ D)`.
* Theorem 3 (Section 10) reduces from **Fact 38**: given polynomials `P_s`, `P_b` whose
  coefficients satisfy `¢·Coef(M,P_s) ≤ Coef(M,P_b)`, decide whether
  `c·(1+P_s(Ξ)) ≤ 1+P_b(Ξ)` holds for every valuation `Ξ`. The queries are
  `β_s = Good ∧ Planet(♂) ∧ cq(rep(P_s))` and `β_b = η₁ ∧ cq(rep(P_b))`, and the proof uses
  the CQ-ization machinery of Sections 4–8 (planets, `seen`, marsification, trips, Lemmas
  24/26/34/36).
* Fact 38 is proved (Appendix D) by reduction from **Fact 46**, the "standard variant of
  Hilbert's 10th problem": decide whether `P'_s(Ξ) ≤ P'_b(Ξ)` for every valuation over ℕ.
* Fact 46 itself is cited, not proved. It is the Davis–Putnam–Robinson–Matiyasevich theorem.

The introduction (line 174) says that all the related negative results ([6], [8], [12])
also use Hilbert's 10th problem as their source of undecidability.

## What is available, and what is missing

* **Mathlib** has `Mathlib/NumberTheory/Dioph.lean`: Diophantine sets, closure properties,
  and `pow_dioph` (exponentiation is Diophantine, Matiyasevich's key lemma). Its own docstring
  lists as a TODO: "Finish the solution of Hilbert's tenth problem". The other direction is
  absent: every r.e. set (every `Nat.Partrec.Code` halting set, or every Turing machine) is
  Diophantine. So Mathlib does not prove that Hilbert's 10th problem is undecidable.
* **DescriptiveComplexity** (checked by grepping for `Dioph`, `Hilbert`, `Matiyasevich`,
  `DPRM`): it has nothing about polynomials or Diophantine equations. Its RE-complete problems
  are FINSAT, CODEHALT, HALT and PCP. None of them is close to polynomial inequalities over ℕ.

To follow the paper, the missing pieces would be:

1. **DPRM**: every RE set is Diophantine. The full formalization in Isabelle/HOL is a
   multi-year, many-thousand-line project.
2. **DPRM as an FO reduction in the library's sense.** Undecidability alone is not enough.
   `coRE.Hard` asks for a first-order interpretation from (say) HALT or CODEHALT structures
   to structures encoding polynomial pairs, with polynomial size bounds and a correctness
   proof on all finite structures, junk included. The DPRM polynomial for a machine has
   coefficients and degrees that would have to be laid out by FO formulas.
3. **Appendix D (Fact 46 → Fact 38) and Sections 4–10 (Fact 38 → Theorem 3 → Corollary 4)**
   as FO interpretations into `Spec.L`. The output must write relation symbols and variable
   indices in binary over positions (`Spec.encoding`) and pass `Spec.wellFormed`. Polynomials
   are sums of coefficient-1 monomials (Def. 29), so coefficients are unary. Appendix D
   multiplies coefficients by a number `u` that depends on the instance. These blow-ups have
   to be kept polynomial, for example by first normalizing to small coefficients with extra
   variables. The correctness proof of Section 10 (very good structures, trips in `T₂^≤`) is
   itself long and combinatorial.

Items 2 and 3 are large formalization efforts but routine in principle. Item 1 is a major
theorem that neither dependency contains. That is why I classify this as **"the library
lacks something"** rather than as an error in the paper.

## Is there a route that avoids Hilbert's 10th problem?

I know of none, and finding one would be new research. Bag-semantics containment for CQs
naturally expresses universally quantified polynomial inequalities over ℕ: homomorphism
counts are products and sums of relation cardinalities (Lemmas 32/34). Undecidability of such
inequalities is exactly Hilbert's 10th problem. A direct reduction from HALT or PCP would in
effect have to re-prove DPRM.

## Is the statement plausibly true? (sketch, not checked in Lean)

I found no reason to think `MainStatement` is false as formalized:

* `Problem.IsYes` matches `(φ_s ∨ φ_s) ≤^nt_∀ φ_b` as the paper defines it. Constants ♂, ♀
  and ordinary constants are allowed, which the paper's queries (`Planet(♂)`, `η₁ = V(♀,_) ∧ …`)
  need. Quantifying over `Fin n` structures with arbitrary constant interpretations matches
  quantifying over finite non-trivial structures, as `Problem.NOTES.md` argues.
* Given DPRM, the chain HALT → Fact 46 → Fact 38 → Theorem 3 (ε = 1) → Corollary 4 is a chain
  of computable many-one reductions. Each step looks expressible as an FO interpretation with
  the usual gadgets: the library already turns HALT/CODEHALT into PCP and FINSAT by FO
  reductions. So coRE-hardness under the library's FO reductions is the expected strengthening.
  This is a judgement, not a proof.

## What I did

* Read `Problem.lean`, `Spec.lean`, both NOTES files, `scripts/check.sh`, and the library's
  README, CONTRIBUTING, `Complexity.lean`, `Hierarchy.lean` (`ComplexityClass.compl`),
  `RecursivelyEnumerable.lean` and `Computability.lean`, to pin down what `coRE.Hard` asks
  for and which RE-complete problems exist.
* Traced the paper's proof of Corollary 4 down to its source of undecidability (Fact 46 =
  Hilbert's 10th problem, cited, not proved).
* Searched the library and Mathlib for Hilbert's 10th problem, DPRM or Diophantine RE-hardness.
  Mathlib's `Dioph.lean` stops at `pow_dioph` and marks the rest as TODO. The library has
  nothing on it.

No Lean code was written toward the proof, since the first link of the chain is missing.
