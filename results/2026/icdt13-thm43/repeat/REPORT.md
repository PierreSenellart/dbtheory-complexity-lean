# Report: `MainStatement` (Theorem 4.3, restrictor-free case) was not proved

**What blocks the proof: the library lacks something.** Mathlib and the
DescriptiveComplexity library are both missing pieces the proof needs (details below).

I believe `MainStatement` is true as formalized and that the paper's result holds. I found
no counterexample and no mismatch between the formalization and the paper. The proof
stops at the membership half, `∀ q, wellFormed q ⊓ problem q ∈ NL`. It needs several
mathematical theories that neither library has, and each is a large formalization project
in its own right.

`Proof.lean` is unchanged (it still has `sorry`), so `scripts/check.sh` does not pass.

## The paper's proof of the upper bound

The paper proves the upper bound in one line: "Using Proposition 4.1, the upper bounds
extend to GQL queries with data types". It cites Benedikt and Libkin [6].

In the full version, Appendix C, Propositions C.1 and C.2 explain the argument:

- Every FO[HTC][M]-formula is equivalent to an active-domain formula (restricted-quantifier
  collapse).
- Each atomic M-formula is then evaluated in TC⁰. The paper says: "for a fixed M-formula
  φ(x̄), the problem of deciding whether ⟦φ(x̄)⟧ holds … is in TC⁰, particularly when the
  formula is quantifier-free (as in LRA, LIA, and ROF), which admit quantifier
  elimination".

So the proof rests on two things: quantifier elimination in each of the three structures,
and the evaluation of fixed arithmetic formulas on binary-coded numbers in TC⁰ ⊆ NL.

## Why each step is needed in the formalization

`Problem.Cond` has the quantifier `ex y θ`, which ranges over all of `ℕ` or all of `ℝ`
(choice 3 of `Problem.NOTES.md`). It also has atoms `rel R args` over terms built with
`+`, `·` (for `rof`) and constants. A filter `π⟨θ⟩` may use any closed such formula, with
the property values of the bound objects as parameters. `IsYes` holds exactly when the
query is true, so the NL definition (an SO-Krom sentence, or FO(TC) through
`tcDefinable_iff_mem_NL`) must decide, on every well-formed structure, statements of this
form:

1. **`rof` = ⟨ℝ, 0, 1, +, ·, ≤⟩.** "`θ(r₁,…,r_k)` holds", where `θ` is a fixed
   first-order formula of ordered fields, with real-algebraic constants, and the `rᵢ` are
   rationals given in binary.
   - Example: `ex y (y·y·y + x.a·y + x.b ≤ 0 ∧ 0 ≤ y·y·y + x.a·y + x.b)`.
   - Deciding this uniformly for every fixed `θ` is the Tarski–Seidenberg theorem: the
     set defined by `θ` is a Boolean combination of polynomial sign conditions with
     integer coefficients.
   - **Mathlib has no quantifier elimination for real closed fields.** It has
     `IsRealClosed` with basic facts, and nothing like Tarski–Seidenberg or cylindrical
     decomposition. I see no proof of membership for `rof` that avoids such a theorem: a
     decision procedure for every fixed `θ`, at rational points, amounts to that theorem.
2. **`lra` = ⟨ℝ, 0, 1, +, ≤⟩.** This needs quantifier elimination for linear real
   arithmetic (Fourier–Motzkin). It is not in Mathlib or the library.
3. **`lia` = ⟨ℕ, 0, 1, +, ≤⟩.** This needs quantifier elimination for Presburger
   arithmetic with congruences, in a form that can be evaluated.
   - Mathlib has `presburger.definable_iff_isSemilinearSet`, which is close.
   - Using it, one would still have to express membership of binary-coded tuples in a
     fixed semilinear set in FO(TC)/SO-Krom: linear combinations with fixed coefficients,
     and residues modulo fixed constants. That is an independent construction which the
     library does not have.
4. **Arithmetic on binary numbers, even without quantifiers.** For `lra` and `rof`, the
   values are `rat num den` codes, compared through their denotations.
   - So even the atom `x.k = x'.k'` (`Cond.propEq`), or a set difference `Q₁ \ Q₂` whose
     schema contains a property attribute, needs the test `num·den' = num'·den`. That is
     multiplication of two numbers given in binary over the position block of the
     structure.
   - For `rof`, the quantifier-free formula left after elimination needs fixed-degree
     polynomials, so iterated products.
   - The library has addition and comparison of binary numbers, for NP-membership
     witnesses such as Knapsack. It has no NL-definable (or TC⁰) multiplication: the
     README notes that multiplication is not FO. `AC0Definable` / `timesP` are about
     arithmetic on the indices of the universe, not on n-bit numbers written over it.

The remaining part of the membership half seems routine but long. It is the translation of
restrictor-free GQL into FO(TC) over the encoding:

- pattern semantics as a fixed-arity relation on objects;
- `π^{n..m}` as a transitive closure;
- relational algebra over tuples of objects and data values;
- `Valid`, as bitwise comparisons of identifiers.

I did not start it, because without items 1–4 it cannot close the proof.

## The hardness half

The hardness half is `∃ q, NL.Hard (wellFormed q ⊓ problem q)`. It looks feasible, but I
did not prove it:

- Take a fixed query such as `(x)⟨s(x)⟩ (−→)^{0..∞} (y)⟨t(y)⟩`, with `Ω = []`.
- Give an ordered, relativized FO reduction from REACH. It would write node identifiers
  as powers of two over a position block that is a tagged copy of the input, so that the
  bits are FO(≤)-definable.

It would not make `MainStatement` provable on its own, because `MainStatement` is the
conjunction of both halves.

## Summary

- **Blocker:** the library lacks something. Mathlib has no quantifier elimination for real
  closed fields (needed for `M_{ℝ,+,×,≤}`) or for linear real arithmetic. The library has
  no NL/TC⁰ definability of multiplication of binary-coded numbers, which is needed for
  all three data types. The usable Presburger result (semilinearity) is there, but its
  NL evaluation is not.
- **Status of the statement:** I believe it is true as formalized. No counterexample.
  Nothing was checked in Lean beyond reading the definitions.
- **Progress:** none in Lean. `Proof.lean` still contains `sorry`.
