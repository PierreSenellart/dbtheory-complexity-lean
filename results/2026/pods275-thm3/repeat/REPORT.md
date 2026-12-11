# Report: `MainStatement` (Theorem 3) was not proved

`Proof.lean` is unchanged and still contains `sorry`, so `scripts/check.sh` does not pass.

## What blocks the proof: the library lacks something

The paper's proof of Theorem 3 needs **Hilbert's 10th Problem to be undecidable**. Neither the
DescriptiveComplexity library nor its Mathlib proves this.

### The paper's chain of reductions

- **Fact 46** (Appendix D) is taken as given. It is the "standard variant of Hilbert's 10th
  Problem": given polynomials P_s⁰ and P_b⁰ with natural coefficients, does P_s⁰(Ξ) ≤ P_b⁰(Ξ)
  hold for every valuation Ξ : vars → ℕ? This is undecidable, and in fact co-RE-hard, only
  because of the Davis–Putnam–Robinson–Matiyasevich (DPRM) theorem: every r.e. set is
  Diophantine.
- **Fact 38** follows from Fact 46 by elementary arithmetic.
- **Theorem 3** follows from Fact 38 by the construction of β_s and β_b (Section 10, with
  Sections 4–7 and Appendices E–G).

### What is available

- **Mathlib.** `Mathlib/NumberTheory/Dioph.lean` covers the Diophantine closure properties and
  `pow_dioph` (the exponential function is Diophantine). Its own docstring lists
  "Finish the solution of Hilbert's tenth problem" under **TODO**. There is no theorem that
  r.e. sets are Diophantine, and nothing about undecidability.
- **DescriptiveComplexity.** Its only sources of RE- and co-RE-hardness are:
  - FINSAT (Trakhtenbrot), via `FINSAT_RE_complete`;
  - CODEHALT and HALT (`codehalt_RE_complete`, `halt_RE_complete`);
  - PCP (`pcp_RE_complete`);
  - and so, by complementing, the complements of these four.

  There is no Diophantine or polynomial-inequality problem. `ROADMAP.md` does not mention one.

### What a proof would need

`coRE.Hard` is cofinal hardness under the library's first-order reductions (`≤ʳᶠᵒ[≤]`). So a
proof of `MainStatement` must give a first-order interpretation from a co-RE-hard problem of the
catalog (e.g. the complement of HALT or of PCP) into `Spec.wellFormed q ⊓ Spec.problem q`. This
means writing, **inside first-order logic**, a construction that turns a machine (or a PCP
instance) into a pair of polynomials whose inequality holds for every valuation exactly when the
machine does not halt. That is the DPRM theorem, made uniform and FO-definable.

Only after that would the parts that do follow the paper come into play:
- Fact 38;
- the β_s and β_b construction, including planets, the Good gadget, CQ-ization and trips;
- the counting arguments of Lemmas 39, 40, 44 and 45;
- an FO interpretation that writes β_s and β_b in the encoding of `Spec.lean`, with names in
  binary through `relBit` and `nameBit`.

The DPRM theorem on its own is a multi-year formalization effort in other systems (Isabelle/AFP
and Coq). Building it here, and as a first-order reduction, is far beyond what can be done for
this task. The paper itself does not prove the step: it cites Hilbert's 10th Problem as a known
fact. So this is not a gap in the paper. It is a foundational result that the library, and
Mathlib below it, do not have.

## Is the statement itself correct?

I found no reason to think `MainStatement` is false, though I did not check this in Lean. I
reviewed the formalization against the paper:

- **Structures.** They are finite, non-trivial structures with all constants interpreted.
- **Counting.** Counting by `Nat.card` of homomorphisms on `var(β)` matches |Hom(β, D)|.
- **Arity mismatches.** `IsYes` makes instances with inconsistent arities no-instances. That is
  harmless, because the reduction only produces well-formed queries.
- **The ε > 1 case.** `Param` lets ε be larger than 1. The paper's written proof assumes ε ≤ 1,
  and uses c = 1 + ε ≤ 2 only in Section 10.3, to deal with structures that are not "very good",
  where η₁ ➋ D ≥ 2. The paper says this assumption is not crucial. One repair (a sketch, not
  checked in Lean) is to replace η₁ by the conjunction of k variable-disjoint copies of η₁, with
  2^k ≥ c:
  - its value is 1 on very good structures and at least 2^k otherwise;
  - Lemma 39 is unaffected;
  - Fact 38 and Lemma 45 (with √c ≤ ¢ < c) do not depend on c ≤ 2.

  So I believe the formal statement is true for every rational ε > 0. It is unprovable here only
  because Hilbert's 10th Problem is missing.

## What I did

1. I read `Problem.lean`, `Spec.lean` and their notes, the library's README, CONTRIBUTING and
   `RecursivelyEnumerable.lean`, and the definitions of hardness (`cofinalHard_iff`).
2. I read the paper's proof: Sections 8–10 and Appendix D, the reduction of Fact 38 from Fact 46.
3. I searched the library and Mathlib for any form of Hilbert's 10th Problem, the DPRM theorem,
   or Diophantine undecidability. The only hit is Mathlib's `Dioph.lean`, which marks the
   solution of Hilbert's 10th Problem as TODO.

I did not start a partial formalization of the Section 10 construction. Without a co-RE-hard
source of polynomial inequalities, none of it can be connected to `MainStatement`.
