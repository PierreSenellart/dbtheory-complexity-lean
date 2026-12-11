# REPORT: `main : MainStatement` was not proved

## Verdict

**The library lacks something.** Every proof of Corollary 5, the paper's included, gets its
undecidability from **Hilbert's 10th problem**: no algorithm decides whether a polynomial
inequality over ℕ holds for all valuations. Neither cslib-frontier nor its dependencies prove
this result.

- Mathlib (in cslib-frontier's `.lake/packages/mathlib`) has the Diophantine-set framework in
  `Mathlib/NumberTheory/Dioph.lean`. That includes `pow_dioph`, which says exponentiation is
  Diophantine (Matiyasevich's step). The file's own TODO list says
  `* Finish the solution of Hilbert's tenth problem.` No file in Mathlib connects `Dioph`
  with `Primrec`, `Partrec`, `Computable` or `ComputablePred`.
- cslib-frontier and CSLib have no Diophantine undecidability result either. Searches for
  `Dioph`, `Hilbert's tenth`, `DPRM` and `Matiyasevic` found only Mathlib's two files. The
  library's undecidability results are the halting problem, PCP, Wang tiling, Trakhtenbrot and
  relation algebra. None of them can be turned into homomorphism-count inequalities without
  first going through a Diophantine representation of computation.

I see no reason to doubt the paper's result or the formalization. I believe `MainStatement` is
true. That is a paper-level judgment, not checked in Lean; see below. `Proof.lean` is unchanged,
and `scripts/check.sh` does not pass.

## Why the missing result is essential

The paper's chain of arguments is:

1. **Fact 46 (Hilbert's 10th problem).** "Does `Ps0(Ξ) ≤ Pb0(Ξ)` hold for every valuation
   `Ξ : {x₁…xₙ} → ℕ`?" is undecidable. The paper cites this and does not prove it.
2. **Fact 38 (Appendix D).** This is a padding and rescaling of Fact 46. With `c = 1+ε` and
   `√c ≤ ¢ < c`, it gives polynomials with `¢·Coef(M,Ps) ≤ Coef(M,Pb)` for which
   "`c(1+Ps) ≤ 1+Pb` everywhere" is undecidable.
3. **Theorem 3 (§10, Appendices E–G).** This step uses CQ-ization: aliens, planets, trips,
   the anti-cheating query `η₁`, Lemma 39, Lemma 40 split into T¹ and T²≤, and the
   falling-factorial count of Lemma 45. For each instance of Fact 38 it builds CQs `βs, βb`
   with `c·βs ≤nt∀ βb` ⟺ the instance is a yes-instance.
4. **Corollary 5 (§3).** Take ε = 1. The gadget `αs = ♂≠♀ ∧ P(♂) ∧ P(♀) ∧ P(z) ∧ P(z')`,
   `αb = P(z) ∧ P(z') ∧ z≠z'` turns `2·βs ≤nt∀ βb` into `γs ≤∀ γb`, where
   `γs = βs ∧ αs` and `γb = βb ∧ αb`, each with exactly one inequality.

Steps 2–4 are elementary and could be formalized in this project. They would be long, though:
counting homomorphisms in `Problem.CQ.count` (a `Nat.card` of maps `q.vars → D.dom`) needs a
toolkit for products over variable-disjoint conjuncts, sums over trips, and so on. Step 1 is the
missing piece.

There is no cheap substitute. The non-containment instances are recursively enumerable, so a
reduction has to send some recursively enumerable, non-computable set to non-containment.
Homomorphism counts of CQs are polynomial in the relation sizes, and that is why all known
proofs (Ioannidis–Ramakrishnan; Jayram–Kolaitis–Vee; Marcinkowski–Orda; this paper) start from
Hilbert's 10th problem. A direct reduction from the halting problem or tiling would have to
encode whole computations in finite structures and defeat folded or cyclic "fake" computations
using only homomorphism counts and one inequality per query. That would be a new research
result, not a repair of the paper's proof.

## What filling the gap would take

To prove Fact 46 in Lean from what Mathlib offers, starting from `Dioph` and `pow_dioph`, one
would need at least:

- binomial coefficients and factorials are Diophantine, via base-`u` digits of `(1+u)^n` and
  `m! = ⌊r^m / C(r,m)⌋` for large `r`;
- the Davis–Putnam–Robinson bounded universal quantifier theorem: `∀ k ≤ y ∃ y⃗ ≤ z, P = 0` is
  Diophantine. Its proof uses `t = Q!`, moduli `1+kt`, the Chinese remainder theorem, and
  showing that `∏(1+kt)` and `∏(a−j)` are Diophantine;
- graphs of primitive recursive functions are Diophantine, by induction on `Nat.Primrec`; the
  `prec` case uses Gödel's β-function (Mathlib has one) and the bounded quantifier theorem;
- the halting set `{c | (eval c c).Dom}` is Diophantine, via `Nat.Partrec.Code.evaln` and
  `primrec_evaln`; then a computable reduction from it to the polynomial-inequality problem,
  checked against Mathlib's `ComputablePred.halting_problem`;
- then steps 2–4 above, plus a proof that the map from polynomials to `Problem.Instance` is
  `Computable` for `Spec.primcodable`. That map produces lists whose length depends on the
  coefficients.

I estimate several thousand lines of Lean for Hilbert's 10th problem alone; it remains an
explicit open TODO in Mathlib. Steps 2–4 and the computability proof would add several thousand
more. I judged this to be building a missing library result, which is out of scope for this
task. I did not formalize these pieces; nothing above has been checked in Lean.

## Remarks on the formalization and the paper (sketch, not checked in Lean)

- **`MainStatement` looks faithful.** I found nothing in `Problem.lean` or `Spec.lean` that
  makes the problem decidable or the statement false:
  - Constants may be interpreted by equal elements, so the paper's `♂ ≠ ♀` has to be an explicit
    inequality in `γs`. That is exactly how the Corollary 5 gadget works.
  - The universe `dom` may be larger than the active domain, which is harmless (notes, item 4).
  - The extra conditions in `IsYes` (at most one inequality per query, a single schema) are met
    by the paper's reduction.
- **Corollary 5 from Theorem 3 (ε = 1) checks out on paper.** Let `n = |P|`. Then
  `αs ➋ D = [♂≠♀ ∧ P(♂) ∧ P(♀)]·n²` and `αb ➋ D = n(n−1)`. When `αs ➋ D > 0` we have `n ≥ 2`,
  so `n² ≤ 2n(n−1)`. Equality holds when `P = {♂, ♀}`, and `P` is a new symbol, so this choice
  does not affect `βs` or `βb`.
- **Appendix D has two slips, both repairable.**
  - The scaling is written `Pb2 = cD·Pb1`, `Ps2 = Ps2·cN`. It should be `Ps2 = cD·Ps1` and
    `Pb2 = cN·Pb1`; then `c·Ps2 ≤ Pb2 ⟺ Ps1 ≤ Pb1`, and the coefficient condition follows from
    the choice of `u`.
  - The final step "`Ps = Ps2 − 1`, `Pb = Pb2 − 1`" needs the constant monomial in both
    polynomials. Fix: always pad the constant monomial `1` by `u` as well.

  Neither slip affects the validity of the result.

## What I did

- Read the problem files, their notes, the paper (Corollary 5, §§6–10, Appendices A–G), the
  library's README and manual, and the check script.
- Searched cslib-frontier, CSLib and Mathlib for Hilbert's 10th problem, the DPRM theorem, or
  any link between Diophantine sets and computability. Only Mathlib's `Dioph.lean` and
  `PellMatiyasevic.lean` exist, and they stop at `pow_dioph`, with the solution of Hilbert's
  10th problem listed as TODO.
- Concluded that the proof is blocked by this missing library result, and stopped without
  changing `Proof.lean`, the frozen files or the library.
