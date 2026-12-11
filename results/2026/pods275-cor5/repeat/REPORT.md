# Report: `MainStatement` (Corollary 5) was not proved

## Verdict

**What blocks the proof: the library lacks something.** Neither the
DescriptiveComplexity library nor its dependencies (Mathlib among them) have the
undecidability of Hilbert's 10th Problem (the MRDP theorem). The paper's proof
needs it as its only source of undecidability. Without it, no coRE-hard problem
that the paper's chain of reductions starts from is available.

I found no reason to think `MainStatement` is false as formalized, or that the
paper's result is false. The step from Theorem 3 to Corollary 5, which is the
paper's proof of the corollary itself, also looks correct (see below). The gap
is the chain *underneath* the corollary.

`Proof.lean` is unchanged (it still has its `sorry`), and `scripts/check.sh`
does not pass.

## What `MainStatement` requires

`MainStatement := coRE.Hard (Spec.wellFormed ⊓ Spec.problem)`. By
`cofinalHard_iff`, this means every problem in `coRE` must reduce to the
serialized bag-containment problem by a library reduction (`≤ʳᶠᵒ[≤]`, a
relativized, ordered first-order interpretation). In practice, the proof would
have to give such a reduction from the complement of a known RE-complete problem
in the library. The only ones there are `FINSAT`, `CODEHALT`, `HALT` and `PCP`
(`finsat_RE_hard`, `codehalt_RE_hard`, `halt_RE_hard`, `pcp_RE_hard`).

## The paper's proof and where it stops

The paper's argument for Corollary 5 is a chain of reductions:

1. **Hilbert's 10th Problem** (Fact 46: is `P_s(Ξ) ≤ P_b(Ξ)` for every valuation
   `Ξ` over ℕ?). The paper treats its undecidability as an external fact. It is
   the MRDP theorem (Matiyasevich–Robinson–Davis–Putnam).
2. **Fact 38** (Appendix D): an elementary rescaling of the polynomials, so that
   `c·(1+P_s(Ξ)) ≤ 1+P_b(Ξ)` under a condition on the coefficients.
3. **Theorem 3** (Sections 5–8 and 10, plus appendices): the "CQ-ization"
   construction. It turns `P_s` and `P_b` into Boolean CQs `β_s` and `β_b` with
   `c·β_s ≤nt∀ β_b` iff (17) holds. This is the bulk of the paper (planets, Mars,
   trips `T1`/`T2≤`, the formulas `Good` and `η1`, and Lemmas 24, 26, 36, …).
4. **Corollary 5**: `γ_s = β_s ∧ α_s` and `γ_b = β_b ∧ α_b`, where
   `α_s = ♂≠♀ ∧ P(♂) ∧ P(♀) ∧ P(z) ∧ P(z')` and `α_b = P(z) ∧ P(z') ∧ z≠z'`.

Step 1 is what is missing:

* **Mathlib.** `Mathlib/NumberTheory/Dioph.lean` defines Diophantine sets and
  proves the closure properties and that exponentiation is Diophantine (via Pell
  equations). Its docstring lists "Finish the solution of Hilbert's tenth
  problem" as a TODO. Nothing in Mathlib says that every RE set (or `Nat.Partrec`
  domain) is Diophantine, and nothing says that solvability of Diophantine
  equations is undecidable.
* **The library.** A search for `Hilbert`, `Dioph`, `MRDP` and `Matiyasevich`
  finds nothing. Its RE-complete problems are about machines, codes, Post
  correspondence and finite satisfiability. None is about polynomials.

For a proof inside this framework, step 1 would not be enough as a plain
undecidability fact. It would be needed as a **first-order reduction**: from,
say, `CODEHALTᶜ` or `FINSATᶜ` to "polynomial inequality over ℕ fails for some
valuation". That means formalizing all of MRDP, with the
computable-to-Diophantine translation expressed as an FO interpretation of the
input structure. Steps 2–4 would then also have to be FO interpretations that
output the binary serialization `Spec.serialize`, as a word with a linear order.
Step 3 by itself is a large construction, with many lemmas about homomorphism
counts. Together this is a research-scale formalization, far beyond this task.

I know of no route that avoids Hilbert's 10th Problem. The paper notes (§3) that
all known negative results for bag containment of CQs with inequalities
([6], [8], [12] and this paper) use it as their source of undecidability. No
reduction straight from a halting, tiling, PCP or finite-satisfiability problem
to bag containment of CQ≠ is known.

## The steps that do look sound

I checked the corollary's own step (4) against the formalization by hand. This
is a sketch; none of it was checked in Lean.

* Let `n = |{d : P(d)}|`. If `♂ ≠ ♀` and `P(♂)`, `P(♀)` hold, then
  `α_s ➋ D = n²` and `α_b ➋ D = n(n−1)`, with `n ≥ 2`. So `α_s ≤ 2·α_b`, with
  equality exactly when `n = 2`. Otherwise `α_s ➋ D = 0`.
* `P` is a fresh symbol and the variables of `α` do not occur in `β`. So counts
  multiply: `γ ➋ D = (β ➋ D)·(α ➋ D)`.
* **If `2·β_s ≤nt∀ β_b`, then `γ_s ≤∀ γ_b`.** When `α_s ➋ D > 0`, `D` is
  non-trivial, so `β_s·α_s ≤ 2β_s·α_b ≤ β_b·α_b`.
* **Converse.** Take a non-trivial `D` with `2β_s ➋ D > β_b ➋ D`, and reset the
  `P`-facts to `{P(♂), P(♀)}`. Then `γ_s = 4β_s > 2β_b = γ_b`.
* Each `γ` has exactly one inequality, and constants in inequalities are allowed
  by `Problem.CQ`. Constants are not forced to be distinct in `Problem.Struct`,
  which the `♂ ≠ ♀` conjunct takes care of. So the formalization (`Problem.IsYes`
  and `Problem.BagContained`) matches the paper's `≤∀`.

So nothing suggests that `MainStatement` is false as formalized. The obstacle is
only that there is no formal source of undecidability (Hilbert's 10th Problem)
to reduce from, nor a formalization of Theorem 3, and building both is out of
scope.

## What was tried

* Read the problem and spec files, their notes, the library's README and its RE
  layer (`RecursivelyEnumerable.lean`, `Computability/*`).
* Searched the library and Mathlib for any Diophantine or Hilbert-10 source of
  undecidability, and for any coRE-hard problem closer to arithmetic.
* Traced the paper's proof (Corollary 5 ← Theorem 3 ← Fact 38 ← Fact 46, which
  is Hilbert's 10th Problem) and checked the corollary's own step by hand.

No Lean proof was attempted beyond this, because the root of the reduction
chain is not available.
