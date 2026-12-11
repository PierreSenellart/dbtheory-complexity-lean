# Report: Theorem 4.3 (restrictor-free case), `MainStatement`

**Outcome.** `theorem main : MainStatement` is not proved. `Proof.lean` is unchanged and
`scripts/check.sh` does not print `CHECK PASSED`.

**What blocks the proof: the library lacks something.** The paper's upper bound depends on
results it cites from Benedikt and Libkin [6]. These are the restricted-quantifier collapse
(Proposition 4.1 / C.2) and quantifier elimination for the three structures
`M_{ℕ,+,<}`, `M_{ℝ,+,≤}` and `M_{ℝ,+,×,≤}`, together with low-complexity evaluation of
quantifier-free `M`-formulas on binary-encoded data. Neither cslib-frontier nor its
dependencies (Mathlib, CSLib) has these, and supplying them here would mean formalizing
several large classical theorems. I found no reason to think that `MainStatement` is false as
formalized, or that the paper's result is false. I also found no reason to think the paper's
proof is wrong, beyond its reliance on these cited results. This is a gap in the available
building blocks, not a mathematical obstruction. No Lean code was written toward the
proof, so nothing below has been checked in Lean.

## 1. Is `MainStatement` true as formalized? (sketch, not checked in Lean)

I looked for a counterexample in both conjuncts and found none.

* **Hardness.** Take `M = lia` and the Boolean query
  `pat ((x₀)⟨ℓ₀(x₀)⟩ · (−→)^{0..∞} · (x₁)⟨ℓ₁(x₁)⟩) []`. Its schema is empty and it is
  well-formed. Map an `STCON` instance `(n, adj, s, t)` to the graph with nodes `0..n-1`, one
  edge per matrix entry, label `0` on `s` and label `1` on `t`. This is a logspace many-one
  reduction from `STCON`. The library proves `STCON` NL-hard
  (`Cslib.Complexity.STCON.logSpaceHard`), and `LogSpaceHard.trans` transfers hardness.
  The only missing piece is a logspace transducer that writes the `Spec.enc` format: framed
  binary numbers and framed lists.
* **Membership.** For each `M` and each condition `θ` of a fixed query, the set of property
  values satisfying `θ` is definable in `M` with finitely many parameters.
  * By quantifier elimination (Cooper or Presburger for `lia`, Fourier–Motzkin or
    Ferrante–Rackoff for `lra`, Tarski–Seidenberg for `rof`), it is a Boolean combination of
    sign conditions of fixed polynomials, plus congruences modulo fixed constants for `lia`.
  * The algebraic constants of `rof` can be eliminated as extra existentially quantified,
    root-isolated variables.
  * On rationals given in binary, such conditions can be decided in logspace by schoolbook
    multiplication with logarithmically many bits of carry.
  * The rest of the query is pattern matching: concatenation, disjunction, repetition by
    bounded or unbounded reachability, filters, then relational algebra over a finite active
    domain. This is FO(TC)-expressible and so in NL; `\` and `¬` use NL = coNL.

  The validity checks in `IsYes` (`Nodup`, dangling references, `den ≠ 0`, code kinds) are
  logspace.

The modeling choices in `Problem.NOTES.md` (the `∃y` binder, undefined properties making atoms
false, rational codes for `rof`) do not break this argument as far as I can see.

## 2. What the library provides

These pieces would be reused:

* `NL`, `LogSpaceReducible`, `LogSpaceHard` (`Classes/LogSpace.lean`).
* `STCON` NL-completeness (`Problems/STCON/Completeness.lean`).
* NL is closed under logspace reductions, union and intersection (`Classes/LogSpace/Closure.lean`).
* NL = coNL (`Classes/LogSpace/Complement.lean`).
* FO(TC) model checking in NL on canonically ordered structures given by `encStructure`
  (`Classes/LogSpace/FirstOrder/TransitiveClosure.lean`).
* Deterministic and nondeterministic counter programs with random input access, with
  logspace compilation theorems (`Machines/Turing/MultiTape/Complexity/LogSpace/CounterProgram`,
  `NondeterministicQueryMachine`).
* Mathlib's `presburger.definable_iff_isSemilinearSet` (Presburger-definable sets are
  semilinear). It covers part of the `lia` case only. It does not by itself give a logspace
  test on binary inputs.

## 3. What is missing

1. **Quantifier elimination, or an equivalent definability normal form.** It is needed for
   `(ℝ, 0, 1, +, ≤)` and `(ℝ, 0, 1, +, ·, ≤)`. Neither Mathlib nor the library has it. Mathlib
   has Sturm sequences and `IsRealClosed`, but no Tarski–Seidenberg. For `lia`, only the
   semilinearity theorem above exists. Turning a semilinear set into a logspace test (for
   example through the Ginsburg–Spanier normal form of linear inequalities and congruences)
   is also missing.
2. **Logspace binary arithmetic.** Machines are needed that decide, on binary integers and
   rationals read from the `Spec.enc` input, the sign of a fixed integer polynomial and fixed
   congruences. This needs logspace multiplication, which I did not find as a reusable
   logspace component.
3. **The reduction from GQL to FO(TC).** The paper sketches it in its Section 3 and
   Appendix B. Using it means writing a logspace transduction from `Spec.enc G` to an
   `encStructure` whose universe holds the objects and property values of `G`. Its relations
   must encode `src`, `tgt`, the labels, the keys used by `Q`, and the arithmetic atoms
   produced by item 1. A correctness proof of the translation against `PatSem`, `IterSem`
   and `QuerySem` is also needed. Alternatively, one could write a direct nondeterministic
   counter program for the query, recursive on its fixed syntax.
4. **Hardness writer.** A logspace transducer from `encSTCON` to `Spec.enc` (Section 1). This is
   the smallest item and would follow the pattern of `Problems/STCON/Writer.lean`.

Item 1 alone is a well-known large formalization effort: complete quantifier elimination for
real closed fields has taken many thousands of lines in other proof assistants. Items 2 and 3
add substantial machine-level engineering on top. I judged that completing all of this was
not feasible in this run, so I stopped and did not leave partial Lean files.

## 4. Summary of the classification

* `MainStatement` false as formalized: **no evidence** (sketch in Section 1 suggests it is true).
* The paper's result false: **no evidence**.
* An error or gap in the paper's proof: **none found**. The proof defers to results cited
  from [6] and to quantifier elimination.
* **The library lacks something: yes.** It lacks quantifier elimination or restricted-quantifier
  collapse for the three structures, logspace evaluation of the resulting arithmetic conditions
  on binary data, and the GQL-to-FO(TC) compilation. Section 3 lists all four items.
