# Report: `main : MainStatement` (Theorem 3) was not proved

## Verdict

**What blocks the proof: the library lacks something.** The paper's only source of
undecidability is Hilbert's 10th Problem (H10). H10 is not in the DescriptiveComplexity
library, and it is not in Mathlib either. To prove `MainStatement` in this framework, H10
would have to be available as a first-order reduction from one of the library's
RE-complete problems. Building that means formalizing the DPRM theorem (Matiyasevich's
theorem) *as a first-order interpretation*. That is far too large a project to take on here.

I believe `MainStatement` is true as formalized. I found no discrepancy between the
formalization and the paper that would make it false, and no error in the paper's proof.
I did not check the whole of the proof's hard direction line by line (Sections 10.3–10.5
and the appendices). Nothing below was checked in Lean. `Proof.lean` is left unchanged,
with its `sorry`, so `scripts/check.sh` does not pass.

## What `MainStatement` requires

`MainStatement` says `∀ q, coRE.Hard (Spec.wellFormed q ⊓ Spec.problem q)`.
- `coRE = RE.compl`, and the library's classes use *cofinal* hardness
  (`ComplexityClass.ofMem`, `cofinalHard_iff`).
- So for every ε one needs a first-order reduction (`≤ᶠᵒ`, `≤ᶠᵒ[≤]` or `≤ʳᶠᵒ[≤]`) from a
  co-RE-hard problem to the problem. In practice: take an RE-complete problem `Q` of the
  library (FINSAT, CODEHALT, HALT or PCP), build an FO interpretation turning its
  structures into encodings of pairs `(βs, βb)` in the format of `Spec.encoding`, and prove
  that `Q` holds iff `(1 + ε)·βs ≤∀^nt βb` fails.
- A computable many-one reduction is not enough. The library has no bridge from
  "undecidable" (Mathlib's `ComputablePred` or `REPred`) back to hardness under FO
  reductions. `mem_RE_iff_rePred` only identifies *membership* in RE.

## The paper's proof and where it meets the library

The paper (full version, Section 10 and Appendix D) proves Theorem 3 in three steps:

1. **Fact 46 (H10).** It is undecidable whether `P's(Ξ) ≤ P'b(Ξ)` holds for every valuation
   `Ξ : vars → ℕ`.
2. **Fact 38 (Appendix D).** This is reduced to a normalized form: the coefficient condition
   `¢·Coef(M, Ps) ≤ Coef(M, Pb)`, and the question `c(1 + Ps(Ξ)) ≤ 1 + Pb(Ξ)` for all `Ξ`,
   with `c = 1 + ε`. It is elementary arithmetic: add `u·M` to both sides, scale by the
   numerator and denominator of `c`.
3. **Section 10.** The CQs are `βs = Good ∧ Planet(♂) ∧ cq(rep Ps)` and
   `βb = η1 ∧ cq(rep Pb)`.
   - Monomials are written as products of unary atoms (`rep`).
   - The "planets" and "CQ-ization" machinery of Sections 4–7 turns the UCQ `rep P` into
     one CQ.
   - The easy direction uses the structure `mr(D_Ξ)`.
   - The hard direction (Sections 10.3–10.5) studies "very good" structures and bounds the
     contribution of the trips in `T2≤`.

Steps 2 and 3 could in principle be formalized. They are long but elementary
combinatorics on homomorphism counts. Step 1 is the gap:

- **Mathlib** has Diophantine sets (`Mathlib/NumberTheory/Dioph.lean`, closure under
  `+ × − / % ∣ ≤`) and the key lemma that exponentiation is Diophantine (`Dioph.pow_dioph`,
  through Pell equations). It does **not** have the DPRM theorem (every RE set is
  Diophantine), nor the undecidability of H10.
- **The library** has no Diophantine or polynomial problem at all. Grepping
  `DescriptiveComplexity/` for `Hilbert`, `Dioph`, `Diophantine` and `Matiyasevich` finds
  nothing. Its RE-complete problems (FINSAT, CODEHALT, HALT, PCP) are all combinatorial.
- So "H10 is co-RE-hard under FO reductions" would have to be built from scratch.
  - First DPRM, which on top of `pow_dioph` still needs the arithmetization of computations
    (bounded universal quantifiers and the encoding of runs).
  - Then that construction would have to be a uniform first-order interpretation from
    (say) PCP or HALT structures into encoded polynomials, with correctness proofs.
  - Only then could the paper's construction (steps 2–3) be composed with it, itself also
    as an FO interpretation into `Spec`'s binary-name encoding.

I saw no way to avoid H10.
- Homomorphism counts of Boolean CQs are polynomial in the structure's parameters. Every
  known undecidability proof for bag containment, the paper's and those of its references
  [6], [8], [12], goes through polynomials and H10.
- Reducing PCP, HALT or FINSAT directly to "some non-trivial `D` has
  `(1 + ε)·βs(D) > βb(D)`" would be a new undecidability proof, not the paper's. I do not
  know of one.

## Checks made on the formalization (no reason found to think it is false)

- `Problem.IsYes` matches the paper's `(1 + ε)·βs ≤∀^nt βb`:
  - the comparison is in ℚ;
  - it ranges over all finite structures with `♂ ≠ ♀`;
  - the value of a query is the number of homomorphisms from `var(β)`.
- Named constants and the lack of a unique-name assumption only widen the set of
  instances. The paper's reduction uses only ♀ and ♂, so its instances are included and
  hardness is unaffected.
- The `WellFormed` arity condition holds for the paper's queries, which use a fixed
  signature (unary `Xi`, `V`, `R`, `Planet`, ...).
- Dropping the paper's convenience assumption `ε ≤ 1` is harmless, as the paper itself
  says.
- `Spec.encoding` and the decoder are faithful (`Spec.faithful`, `Spec.decoding`). Through
  them, hardness of `wellFormed q ⊓ problem q` is the expected statement. It is neither
  vacuous nor trivially true. It is not trivially provable either: `coRE.Hard` needs a
  genuine FO reduction from a co-RE-hard problem.

## What was tried

- I read the problem, the spec, their notes, the library's README and CONTRIBUTING, and the
  definitions of `RE`, `coRE`, `ComplexityClass` and `DecisionProblem.compl`.
- I looked through the library's problem catalog for a usable source of undecidability.
- I searched Mathlib for H10 and DPRM.
- I read the paper's Sections 8–10 and Appendix D.

No Lean code toward the reduction was written. Once it was clear that the source of
undecidability is missing and would take a DPRM formalization (and an FO version of it),
the rest of the work could not lead to a proof of `main` within this task.
