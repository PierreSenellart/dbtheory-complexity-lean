# Report: Theorem 4.3 (restrictor-free case), `MainStatement` not proved

## Verdict

**What blocks the proof: the library lacks something.** Neither Mathlib (the pinned
version, v4.36.0) nor DescriptiveComplexity contains the results that the paper's
upper bound rests on:

- quantifier elimination, or any equivalent structure theorem, for the ordered real
  field `M_{ℝ,+,×,≤}` (Tarski–Seidenberg);
- quantifier elimination for `M_{ℝ,+,≤}` (Fourier–Motzkin);
- any way to compute products of numbers written in binary inside the library's NL
  (SO-Krom / FO(TC)).

These would have to be built from scratch. The real-closed-field quantifier elimination
alone is a large formalization project, well beyond this run.

I do **not** claim that `MainStatement` is false, or that the paper's result is false.
As far as I can tell, `MainStatement` is true as formalized, and the paper's proof is
correct at the level of detail it gives. `Proof.lean` is left unchanged, with its
`sorry`. `scripts/check.sh` does not pass.

## What `MainStatement` requires

`MainStatement` has two halves:

1. **Membership:** `wellFormed q ⊓ problem q ∈ NL` for **every**
   `q = (M, Q)`. In the library, NL means SO-Krom definability (`LogSpace.lean`), which
   is equivalent to FO(TC) and to multi-head automata (`mem_NL_iff_automaton`).
2. **Hardness:** NL-hardness for **some** `q`, under the library's relativized ordered
   FO reductions (`hard_NL_iff`).

The blocker is the membership half. It is universally quantified over `q`, so it covers
queries with an `M_{ℝ,+,×,≤}`-data type and arbitrary M-conditions. `Cond` has `∃y`
over all of ℝ, plus `¬`, `+`, `·` and `≤`.

## Why membership needs quantifier elimination

Take `q` with `M = rof`, and `Q = pat (filter (node (some 0)) θ) []`. Here `θ` is any
condition built from `rel (le _)`, `app mul`, `app add`, `ex`, `not`, `and` and `or`,
over the property terms `prop 0 a₁, …, prop 0 a_k`. This is a well-formed, Boolean,
restrictor-free query. Its yes-instances are the valid graphs with a node `n` whose
properties `a₁, …, a_k` are defined, with rational values `r₁, …, r_k`, such that
`(ℝ, +, ·, ≤) ⊨ φ_θ(r₁, …, r_k)`. Here `φ_θ` is an arbitrary first-order formula of the
ordered field.

The rationals are given in binary (`ValueCode.rat`, `Spec.Field.num` / `den`). So to
place this problem in NL, one needs, for every fixed `φ`, an NL procedure (an SO-Krom
or FO(TC) formula over the encoding) that decides `φ(r̄)` at rational points given in
binary.

The only known route is the paper's own, through Benedikt–Libkin (Proposition 4.1 /
C.1–C.2, reference [6]). It has two steps:

- Eliminate the quantifiers. `φ` then becomes a fixed Boolean combination of sign
  conditions `P(r̄) > 0`, `P(r̄) = 0`, with fixed integer polynomials `P`. Algebraic
  constants of `Const rof` can be removed the same way, first being replaced by their
  defining formulas.
- Evaluate each sign condition with TC⁰ ⊆ NL arithmetic: clear the denominators, then
  compute iterated products and sums of `O(n)`-bit integers.

Every other route I know of also uses a structure theorem for semialgebraic sets, such
as cell decomposition or o-minimality. None of these is in Mathlib. The same holds for
`M = lra`, with Fourier–Motzkin elimination over ordered divisible groups. Even the
quantifier-free atom `propEq` (`x.k = x'.k'`) on `rat` codes already needs
cross-multiplication `num₁·den₂ = num₂·den₁` of binary numbers, because `rat 1 2` and
`rat 2 4` must compare equal (`Problem.NOTES.md`, choice 7).

## What is and is not available (checked in the sources)

- **Mathlib, real closed fields:**
  - `Mathlib/FieldTheory/IsRealClosed/{Basic,Real}.lean` defines `IsRealClosed` and
    proves that ℝ is real closed.
  - `Mathlib/Algebra/Polynomial/Sturm/Sequence.lean` defines Sturm sequences, with
    basic lemmas only.
  - There is no quantifier elimination for real closed fields. `ModelTheory/Algebra/Field`
    covers fields, characteristic and algebraically closed fields only. A search for
    "quantifier elimination", "Tarski" and "Fourier" in `Mathlib/ModelTheory` finds no
    such theorem.
- **Mathlib, `(ℝ, +, ≤)`:** nothing.
- **Mathlib, Presburger arithmetic:**
  - `Mathlib/ModelTheory/Arithmetic/Presburger/Definability.lean` proves
    `definable_iff_isSemilinearSet`: Presburger-definable subsets of `ℕ^k` are
    semilinear.
  - This gives a possible route for `M = lia` only. A linear set `v + ℕ·t₁ + … + ℕ·t_m`
    with fixed `v`, `tᵢ` can be recognised on binary inputs by a nondeterministic
    finite automaton. It reads the bits least-significant first, guesses the bits of
    the coefficients, and keeps bounded carries. That automaton would still have to be
    built as an FO(TC) formula over the encoding.
- **DescriptiveComplexity:**
  - `Numbers/Binary.lean` and `Numbers/BinRel.lean` provide binary numbers over
    positions, with FO comparison.
  - `HeadArith.lean`, `LogTime/BitSum/Times.lean` and the AC⁰ layer do arithmetic on
    element *ranks*, i.e. numbers below the size of the universe.
  - `Counting/Digits` concerns digits of counting functions (FP / #P).
  - The library has no multiplication of `n`-bit binary numbers in NL / FO(TC), and no
    quantifier elimination. A search for "quantifier elimination", "real closed" and
    "Fourier" in the library finds nothing.

## What a complete proof would need

The membership half would need, roughly in decreasing order of effort:

1. Quantifier elimination for real closed fields, for `M = rof`, with a translation of
   `Problem.Cond rof` into the resulting quantifier-free normal form. This is the main
   obstacle: formalizations of Tarski–Seidenberg in Coq and Isabelle took several
   thousand lines, on top of substantial polynomial libraries.
2. Fourier–Motzkin quantifier elimination for `M = lra`.
3. For `M = lia`, an NL recogniser for semilinear sets on binary inputs, on top of
   Mathlib's semilinearity theorem.
4. NL arithmetic on binary numbers: iterated products of a fixed number of `O(n)`-bit
   integers, and their comparison. This could be done through
   `mem_NL_iff_automaton`, with a head holding the carry.
5. An FO(TC) translation of restrictor-free path patterns and relational algebra
   (paper, Lemma 1 / Lemma 3). Repetition is transitive closure. Difference needs
   complement, which the library provides (`NL_eq_coNL`). Data values in tuples are
   compared as rationals, which uses item 4.

The **hardness half** looks feasible with the library as it is. Take `M = lia` and the
query `pat (filter (node 0 · fwd^{0..∞} · node 1) (label s 0 ∧ label t 1)) []`, then
build a relativized ordered FO reduction from `REACH` (`reach_NL_hard`):

- copy the input order lexicographically with tags, to get `le` and the kind blocks;
- give node `v` the identifier `2^{rank v}`, i.e. a single bit at position `v`;
- give the edges pair identifiers over a 2-dimensional position block.

I did not write it. It is a sizeable but routine construction, and it cannot give
`MainStatement` while the membership half is out of reach.

## What was done

I read `Problem.lean`, `Spec.lean`, both notes, the library's definitions of `NL`,
hardness and binary numbers, and the paper's upper-bound argument: Section 4.1,
Proposition 4.1, and Appendix C, Propositions C.1–C.2, which defer to Benedikt and
Libkin. I then checked Mathlib and the library for the results that argument needs, as
listed above.

No Lean code was added. `Proof.lean` is unchanged.

The claim that membership needs quantifier elimination, or an equivalent theory of
semialgebraic sets, is a sketch, not a Lean-checked argument. It is not an
impossibility proof. It is a judgement that the missing foundations, Tarski–Seidenberg
first, are far larger than this task.
