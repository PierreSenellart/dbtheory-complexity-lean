# Report: Theorem 3 (`MainStatement`) not proved

**Verdict: the library lacks something.** The paper's proof of Theorem 3 reduces from
Hilbert's 10th Problem (H10, Fact 46 in the full version, used through Fact 38). It cites that
result and does not prove it. Neither cslib-frontier nor its dependencies (Mathlib, CSLib)
prove H10, or any other result that some Diophantine set is not computable. There is no
known way around this: no reduction to this problem is known from the undecidable problems the
library does have. So `Proof.lean` is still the original stub (`sorry`), and
`scripts/check.sh` does not pass.

I found no reason to think `MainStatement` is false as formalized. The paper's argument is
sound except for two small, fixable slips in Appendix D (see below). Neither is a real
obstruction.

## 1. What is missing, and how I checked

The undecidability that the proof needs comes entirely from Fact 46 in Appendix D:

> Given polynomials `Ps⁰`, `Pb⁰` (sums of monomials, i.e. natural coefficients), it is
> undecidable whether `Ps⁰(Ξ) ≤ Pb⁰(Ξ)` for every valuation `Ξ : {x₁..xₙ} → ℕ`.

This follows from Matiyasevich–Robinson–Davis–Putnam (MRDP). Write `p² = A − B` with `A`, `B`
having natural coefficients. Then `∀x, p(x) ≠ 0` holds iff `∀x, 1 + B(x) ≤ A(x)`. In Lean,
the missing piece is any statement of this form:

```lean
-- not available anywhere in the dependency tree
theorem exists_dioph_not_computable :
    ∃ S : Set (Fin2 1 → ℕ), Dioph S ∧ ¬ ComputablePred (fun n : ℕ => (fun _ => n) ∈ S)
```

From it, the Fact 46 form follows. Equivalently, the missing fact is that the halting set is
Diophantine.

How I checked (by search, not by Lean):

* `Mathlib/NumberTheory/Dioph.lean` defines `Dioph`, proves it is closed under ∧, ∨, ∃ and the
  arithmetic operations, and proves Matiyasevich's `pow_dioph`. Its module docstring lists
  **"TODO: Finish the solution of Hilbert's tenth problem."** It has no bounded universal
  quantifier theorem, and it does not show that primitive recursive or partial recursive
  graphs are Diophantine.
* I searched cslib-frontier and CSLib for `Dioph`, `Diophantine`, `Hilbert`, `tenth`, `MRDP`,
  `Matiyasevich`, `Minsky`, `counter machine` and `register machine`. None of the hits is
  H10-related. CSLib has unlimited register machines (`Cslib/Computability/URM`), but nothing
  shows they are universal or that their halting problem is undecidable.
* The library's undecidability results are the Turing/`Nat.Partrec.Code` halting problem and
  Rice's theorem, the Post correspondence problem, Wang tiling (Berger), Trakhtenbrot's
  theorem, representability of finite relation algebras, and the Kolmogorov results. None of
  them is about polynomial (counting) inequalities.

**Why no other source of undecidability works.** On a structure `D`, the number of
homomorphisms of a CQ is a polynomial-like count. Every known undecidability proof for bag
containment of CQs and UCQs goes through H10, by evaluating polynomials over all structures.
That includes [6], [8] and [12] in the paper, and Theorems 2 and 3 of this paper. A direct
reduction from halting, PCP, tiling or finite satisfiability would be a new research result,
not a formalization of this paper. The paper's own ε = 0 case is open.

## 2. What closing the gap would take

1. **H10 itself.** This is the bulk of the work. Starting from Mathlib's `pow_dioph`, one would
   need:
   * Diophantine definitions of binomial coefficients, factorials and `∏ₖ (a + b·k)`.
   * Davis's bounded universal quantifier theorem.
   * Closure of graphs of `Nat.Primrec` functions under primitive recursion. Then
     `Nat.Partrec.Code.evaln` (primitive recursive in Mathlib) shows that the halting set
     `{c | (eval c n).Dom}` is Diophantine. With `ComputablePred.halting_problem` this gives
     the statement above.

   For comparison, the Coq and Isabelle formalizations of H10 each run to many thousands of
   lines.
2. **Fact 46 ⇒ Fact 38** (Appendix D), with the two repairs below.
3. **The CQ part.** This is Sections 6, 8 and 10 and Appendices A and E–G:
   * relativization, CQ-ization, marsification, trips and the decomposition Lemmas 24–26;
   * Lemma 39, the very-good case split, Lemma 40 (Observation 47) and Lemmas 44–45, including
     the falling-factorial count of Observation 48.

   All of this is finite combinatorics on homomorphism counts, which looks routine to
   formalize but is long.
4. **The reduction must be computable.** The map from an H10 instance to `Instance` must be
   `Computable` for `Spec.primcodable`, so that `ComputablePred (IsYes ε)` would decide H10.

I did not start parts 2–4 in Lean. Without part 1 they cannot produce `main`. Even proving
them conditionally on H10, as a hypothesis rather than an axiom, would be several thousand
lines.

## 3. Problems found in the paper's proof (all repairable)

I checked these by hand (sketch, not Lean).

1. **Appendix D swaps `c_N` and `c_D`.** The paper sets `Pb² = c_D·Pb¹` and `Ps² = c_N·Ps¹`
   (printed as "Ps² = Ps² · c_N"), where `c = c_N/c_D`. Then it claims `Ps¹ ≤ Pb¹` iff
   `c·Ps² ≤ Pb²`.
   * **Counterexample:** take `c = 3/2` and `Ps¹ = Pb¹ = 1`. Then `Ps² = 3` and `Pb² = 2`, so
     `c·Ps² = 4.5 > 2`, while `Ps¹ ≤ Pb¹`.
   * **Fix:** use `Ps² = c_D·Ps¹` and `Pb² = c_N·Pb¹`. Then `c·Ps² = c_N·Ps¹` and
     `Coef(M,Pb²)/Coef(M,Ps²) = c·Coef(M,Pb¹)/Coef(M,Ps¹) ≥ c·(¢/c) = ¢`, as required.
2. **Appendix D subtracts 1 without a constant term.** It defines `Ps = Ps² − 1` and
   `Pb = Pb² − 1`, which needs both polynomials to contain the constant monomial `1`. That
   fails when `Ps⁰` has no constant term.
   * **Fix:** first replace `Ps⁰`, `Pb⁰` by `Ps⁰ + 1`, `Pb⁰ + 1`, which keeps the inequality.
     Then `1 ∈ Ms`, and both `Coef(1,Ps²)` and `Coef(1,Pb²)` are at least 1.
3. **The proof assumes ε ≤ 1** (Sec. 10.1), but `Problem.Param` allows every ε > 0.
   * Where it is used: only in Sec. 10.3, where the bonus `η₁ ➋ D ≥ 2 ≥ c` covers structures
     that are not very good.
   * **Fix:** for ε > 1, use `k` variable-disjoint copies of `η₁` with `2^k ≥ 1 + ε`. On very
     good structures this is still 1, and otherwise it is at least `2^k`.

With these repairs, the rest of the argument checks out on reading:
* the easy direction, via `mr(D_Ξ)`;
* Lemma 39's injection, which sends the extra aliens and variables to ♀;
* Lemma 40.1 / Observation 47, which uses that ♂ is a non-♀ planet by non-triviality;
* Lemmas 44–45, where very-goodness makes trips injective on `A` and `¢^{|A|} ≥ ¢² ≥ c`.

## 4. Is the formalization faithful?

On reading `Problem.lean`/`Spec.lean` against the paper, I found no gap that would make
`MainStatement` false, or trivially true, while the paper's result holds:
* bag-set semantics counts homomorphisms from `var(β)`;
* non-triviality is `♂ ≠ ♀`, with no unique-name assumption;
* ill-formed inputs count as no-instances;
* the comparison is made in ℚ.

The paper's queries use only ♀ and ♂, the unary symbols `X_i` and the binary symbols `V`, `R`.
All arities are consistent, so the reduction's images would be `WellFormed`. So
`MainStatement` should be provable once H10 is available.

## Files

`Proof.lean` is unchanged (`theorem main : MainStatement := by sorry`). No other files were
added or modified.
