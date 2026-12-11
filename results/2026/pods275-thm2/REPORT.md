# Report: `MainStatement` (Theorem 2) was not proved

**Category: the library lacks something.** The paper's only source of undecidability is
Hilbert's 10th problem, in the form of its Fact 37. Neither DescriptiveComplexity nor Mathlib
provides it, in the form `MainStatement` needs or in any other form. I found no sign that
`MainStatement` is false as formalized, and the paper's proof of Theorem 2 looks correct to me
once Fact 37 is granted. `Proof.lean` is unchanged (it still contains `sorry`), so
`scripts/check.sh` does not pass.

## What `MainStatement` asks for

`MainStatement := coRE.Hard (Spec.wellFormed ⊓ Spec.problem)`. Here
`coRE = RE.compl = ComplexityClass.ofMem (fun P => RE.Mem Pᶜ) …`, and the library's hardness is
*cofinal*: every problem whose complement is `∃SO[new]`-definable must reduce to
`wellFormed ⊓ problem` by a relativized ordered first-order reduction (`≤ʳᶠᵒ[≤]`).

The library has RE-hardness for `FINSAT`, `HALT`, `PCP` and `CODEHALT`. Complementing gives
coRE-hardness of their complements. So in practice a proof needs one *first-order
interpretation*, from structures encoding (say) `FINSAT` or `PCP` instances, to structures in
the bit-level layout of `Spec.lean`, such that

    source instance is a no-instance  ⟺  the image is well-formed and Φ_s ≤∀^nt φ_b.

The image layout is: atom elements; positions; relation names written in binary through
`relBit`; and variable and constant names written in binary through `argBit`.

## Why the paper's proof cannot be followed with what is available

The proof of Theorem 2 (Section 9 of the full version) is a reduction **from Fact 37**:

> Given polynomials `P_s, P_b` with natural coefficients, does `P_s(Ξ) ≤ 1 + P_b(Ξ)` hold for
> every valuation `Ξ`?

The paper takes this as known; it is a direct consequence of the Davis–Putnam–Robinson–
Matiyasevich theorem (DPRM). Given `P_s` and `P_b`, it builds
`Φ_s = Good ∧ Planet(♂) ∧ ⋁_k (♂ ↠ rep M_k^s)` and `φ_b = cq(rep P_b)`, and shows
(15) ⇔ (16) using Lemmas 24, 25, 26 and 36.

Here is what is missing:

1. **Hilbert's 10th problem / DPRM.**
   - Mathlib's `Mathlib/NumberTheory/Dioph.lean` and `PellMatiyasevic.lean` give the
     `Dioph` framework and the fact that exponentiation is Diophantine (`pow_dioph`).
   - They do **not** prove that every recursively enumerable set is Diophantine, and they say
     nothing about undecidability.
   - Searching the library and Mathlib for `Matiyasevich`, `DPRM`, `Hilbert` and `Diophant` in
     an undecidability context finds nothing beyond these files.
   - The library has no problem about polynomials or Diophantine equations among its
     RE-complete problems (FINSAT, CODEHALT, HALT, PCP), and it proves no co-RE-hardness
     result at all.
2. **Even with DPRM, it would have to hold under first-order reductions.**
   - The library's hardness notion is FO-reduction hardness, and it has no bridge from
     *computable* many-one reductions to hardness. Its computability bridge only goes the
     other way: FO reduction ⇒ computable (`Computability/Reduction.lean`).
   - So the DPRM construction itself (a Diophantine polynomial built from a machine or
     PCP/FINSAT instance) would have to be an FO interpretation of polynomial terms.
   - That interpretation would then have to be composed with the paper's CQ-ization, and
     written out in the binary-name layout of `Spec.encoding`.
   - For scale: the library's own RE-hardness of HALT/PCP and the machine infrastructure take
     about 28k lines, and FINSAT hardness alone about 7.5k lines.

## Alternative route considered (not carried out)

I looked for a reduction that avoids Hilbert's 10th problem. A plausible one goes straight
from `∃SO[new]` kernels, mirroring the library's FINSAT hardness proof
(`FinSat.finsat_hard_of_sigmaSONewDefinable`):

- Introduce a truth relation `T_χ` for every subformula `χ` of the kernel.
- Express the semantic constraints as equalities between homomorphism counts:
  - complement: `|T_χ| + |T_¬χ| = |U|^k` and `|T_χ ∧ T_¬χ| = 0`;
  - conjunction: by mutual-inclusion counts;
  - existential quantification: by a functional witness relation (`|W ⋈ W| = |W|`);
  - the instance's diagram: by ground atoms on fresh constants plus a cardinality count.
- Combine all equalities `A_i = B_i` into one inequality,
  `2 + Σ 2·A_i·B_i ≤ 1 + Σ (A_i² + B_i²)`. Products of CQs are CQs on disjoint variables.
- CQ-ize the right-hand side with the paper's `cq(·)`, `Good`, `Planet(♂)` and marsification
  (Lemmas 24–26), as in the proof of Theorem 2.

This is only a paper sketch: none of it is checked, in Lean or in detail. Formalizing it would
take three things:

- the CQ-ization lemmas (Lemmas 13, 19, 24, 25, 26, 36) about `Nat.card` of homomorphism sets;
- the soundness and completeness of the count-equality encoding of a first-order kernel over
  finite structures;
- an FO interpretation from the source structures into the `Spec` layout, with injective binary
  naming of variables and relation symbols, plus proofs about `rank` and `binVal` on
  interpreted structures.

Each is on the scale of the library's FINSAT development. That is far beyond what I could
complete here, so I stopped.

## Is `MainStatement` faithful? (checked by reading, not in Lean)

- `Problem.IsYes` matches `≤∀^nt` in the paper:
  - finite structures;
  - arbitrary interpretation of constants, with `♂ ≠ ♀` required;
  - `|Hom(φ, D)|` counted as functions on `var(φ)`;
  - UCQ values summed with multiplicity.

  The extra conditions (nonempty `Φ_s`, consistent arities) cannot affect hardness, since the
  paper's queries satisfy them.
- The paper's argument goes through in this setting:
  - The (15) ⇒ (16) direction uses non-triviality to get `♂ ∈ Planets ∖ {♀}`.
  - It uses `Good` to make the other factors ≥ 1 (`rep P_b` is pleasant).
  - The ¬(15) ⇒ ¬(16) direction uses `mr(D_Ξ)`, which is non-trivial and ♀-foggy, and in which
    `♀` is not visible from `♂`.
  - Fact 37 follows from Hilbert's 10th problem: for `Q ∈ ℤ[x̄]` write `Q² = A − B` with
    `A, B ∈ ℕ[x̄]`. Then `Q` has no root in ℕ iff `B + 2 ≤ 1 + A` everywhere.
- So I see no counterexample, and I believe `MainStatement` is true. Proving it is blocked
  only by the missing undecidability infrastructure (and its first-order-reduction form), not
  by any error in the statement or the paper.

## State of the files

`Problem.lean`, `Spec.lean`, the notes and the library are untouched. `Proof.lean` is as given:
`theorem main : MainStatement := by sorry`. No auxiliary files were added.
