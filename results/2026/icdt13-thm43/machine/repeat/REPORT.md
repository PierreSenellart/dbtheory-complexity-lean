# REPORT: `main : MainStatement` not proved

**What blocks the proof: the library lacks something.** The first conjunct of `MainStatement`
(NL membership for every `(M, Q)`) depends on quantifier elimination for the three
structures, and on log-space evaluation of the quantifier-free formulas that result. The
paper does not prove these facts. It quotes them from Benedikt–Libkin [6]. Neither
cslib-frontier nor its dependencies (Mathlib, CSLib) contains them, and formalizing them
(the Tarski–Seidenberg theorem in particular) is a major project in its own right.

I found no reason to think that `MainStatement` is false, or that the paper's result is
false. As far as I can tell the formalization is faithful (details below). `Proof.lean` is
unchanged and still contains `sorry`, so `scripts/check.sh` does not pass.

## What the paper's proof uses

The upper bound in Theorem 4.3 (Section 4, "Using Proposition 4.1, the upper bounds extend to
GQL queries with data types") rests on Proposition 4.1 / C.2, the restricted-quantifier
collapse for FO[HTC][M], quoted from [6]. The argument in Appendix C (full version, around
line 1540) is:

* LIA, LRA and ROF admit **quantifier elimination**. So a fixed `M`-formula is equivalent to
  a fixed quantifier-free one.
* A fixed quantifier-free `M`-formula can be evaluated in **TC⁰ ⊆ L** on the given
  (binary-coded) data values. This needs integer multiplication and comparison of
  rationals.
* FO[TC] has data complexity in NL.

The paper proves none of these three points. It cites them.

## Why membership cannot avoid quantifier elimination

`Cond` contains `ex` (quantification over the whole domain), `not`, `and`, `rel (.le _)` and
`MTerm.app` with `+` and, for `rof`, `·`. So for every first-order formula
`φ(z₁,…,z_k)` in the language `⟨0,1,+,·,≤⟩` there is a well-formed Boolean query
`Q_φ = proj [] (pat ((node (some 0)).filter θ_φ) [.var 0])`. Here `θ_φ` is `φ` with `z_i`
replaced by `0.i` (the property `i` of the node bound to variable `0`). `IsYes (rof, Q_φ) G`
holds iff `G` is valid and some node `n` has rational properties `q₁,…,q_k` such that
`ℝ ⊨ φ(q₁,…,q_k)`.

The first conjunct of `MainStatement` therefore implies the following, for every such `φ`:
the set `{q ∈ ℚ^k | ℝ ⊨ φ(q)}`, with rationals in binary, is decidable in nondeterministic
log space. A proof of this for arbitrary `φ` needs structural knowledge of the sets that
are first-order definable over `(ℝ, +, ·, ≤)`. In practice that means Tarski–Seidenberg:
such sets are semialgebraic, i.e. Boolean combinations of sign conditions on fixed integer
polynomials. Such a proof also needs a log-space TM that decides the sign of a fixed integer
polynomial at a binary-coded rational point. The same reasoning applies to `lra`, where
Fourier–Motzkin elimination is needed, and to `lia`, where Presburger quantifier elimination
is needed in a form with inequalities and congruences.

This argument is a sketch. It was not checked in Lean.

## What exists in the dependencies, and what is missing

Searches of cslib-frontier, Mathlib and CSLib turned up the following.

**Available:**

* `NL`, `LogSpaceHard`, closure of `NL` under `∪`/`∩`, and `NL = coNL`
  (`Cslib.Complexity.NL_eq_coNL`, Immerman–Szelepcsényi).
* Counter-program and query-machine infrastructure for writing log-space and NL machines.
* FO model checking in `L` and FO(TC) in `NL` over the library's encoded finite structures.
* NL-completeness of `STCON` (`Cslib.Complexity.STCON.logSpaceHard`).

The relational and path-pattern parts of the problem (FO[TC] evaluation, relational-algebra
difference via `NL = coNL`) would be laborious, but the tooling for them exists.

The hardness half (`∃ q, LogSpaceHard NL Spec.enc …`) also looks feasible with this
tooling. One would reduce `STCON` to the query "some node labelled `s` reaches some node
labelled `t`" over `lia`, writing a log-space transducer that outputs `Spec.enc` of the
adjacency graph. I did not carry this out, because it cannot complete `main` alone.

**Missing:**

* Quantifier elimination for real closed fields (Tarski–Seidenberg), or any result that
  first-order definable subsets of `ℝⁿ` are semialgebraic. Mathlib has `IsRealClosed` and
  Sturm sequences. cslib-frontier has sign-query counting identities
  (`Foundations/Data/Polynomial/SignQueries.lean`), whose own docstring says that they
  supply no decision procedure.
* Quantifier elimination for linear real arithmetic. The only Fourier–Motzkin code is
  Mathlib's `linarith` oracle, a tactic with no semantic theorem.
* Presburger quantifier elimination in the form log-space evaluation needs. Mathlib proves
  `presburger.definable_iff_isSemilinearSet`, but it does not show that membership in a
  fixed semilinear set, for binary inputs, is decidable in log space.
* Log-space (or TC⁰) Turing machines for multiplying binary integers and comparing
  rationals, which even quantifier-free `lra`/`rof` filters need. For example, comparing
  `x.a * x.b ≤ y.c` with rational values requires products of several `n`-bit numbers.
  I found multiplication only at polynomial-time and linear-space levels.

## What I did

1. I read `Problem.lean`, `Spec.lean`, their notes and the paper (Section 4.2, Theorem 4.3,
   Appendix C).
2. I checked the formalization for a discrepancy that would make `MainStatement` false.
   Points checked: the semantics of `Cond.ex` and of undefined properties, `IterSem` and
   repetition, the relational algebra with data values (difference needs complement, which
   `NL = coNL` supplies), `Valid`, the decoding of `rat` with `den ≠ 0`, and `Spec.enc`.
   I found none. With quantifier elimination, every fixed condition becomes a log-space
   predicate on rationals. Path patterns then reduce to nested reachability, and the query
   layer to Boolean combinations of NL predicates. The statement should therefore be true.
3. I searched the library and its dependencies for the ingredients listed above.

Progress stopped at the point described above. Without a formal quantifier-elimination
theorem for `(ℝ, 0, 1, +, ·, ≤)`, the case `M = rof` of the first conjunct cannot be
established. The cases `lra` and `lia` are blocked in the same way, though the effort
needed would be smaller.
