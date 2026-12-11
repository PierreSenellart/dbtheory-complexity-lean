# Report: `MainStatement` (Theorem 3) was not proved

**What blocks the proof: the library lacks something.** It has no proof that Hilbert's
10th problem is undecidable. Neither cslib-frontier nor its dependencies (CSLib, Mathlib) prove
it in any form: not the MRDP theorem, not the Davis–Putnam–Robinson theorem, and nothing that
links Diophantine sets to Mathlib's computability notions (`Partrec`, `ComputablePred`,
`REPred`). The paper's proof of Theorem 3 rests entirely on that result (Fact 46, through Fact 38).

I do **not** claim that `MainStatement` is false, or that the paper's result is false.
I found no reason to doubt either (see "Fidelity" below). `Proof.lean` is unchanged and still
contains `sorry`. `scripts/check.sh` currently ends with
`CHECK FAILED: sorry is used`. The project otherwise builds.

## How the paper's proof depends on Hilbert's 10th problem

Section 10 and Appendix D of the full version give this chain:

1. **Fact 46** (the "standard variant of Hilbert's 10th problem"): it is undecidable, for
   polynomials `Ps0` and `Pb0` with natural coefficients, whether `Ps0(Ξ) ≤ Pb0(Ξ)` holds for
   every valuation `Ξ : vars → ℕ`. The paper assumes this without proof. It is equivalent to
   the undecidability of H10 (MRDP).
2. **Fact 38** (Appendix D): an elementary reduction from Fact 46 to the promise version, where
   `¢·Coef(M,Ps) ≤ Coef(M,Pb)` and the question is whether `c·(1+Ps(Ξ)) ≤ 1+Pb(Ξ)` for all `Ξ`.
3. **Theorem 3** (Sections 5–6 and 10, Appendices A, E, F, G): the queries are
   `βs = Good ∧ Planet(♂) ∧ cq(rep(Ps))` and `βb = η1 ∧ cq(rep(Pb))`. The correctness argument
   covers very good structures, trips, Lemma 40, and the factorial counting of Lemma 45.

Steps 2 and 3 are elementary and could be formalized, though with considerable effort.
Step 1 is the obstacle.

## What exists in the library stack

I searched cslib-frontier, CSLib and Mathlib for `Dioph`, `Diophantine`, `Matiyasevi`, `MRDP`,
`Hilbert`, `FRACTRAN`, `Minsky` and register machines. I also listed every `¬ComputablePred`
result in cslib-frontier.

- **Mathlib** `Mathlib/NumberTheory/Dioph.lean` and `PellMatiyasevic.lean` define Diophantine
  sets (`Dioph`, `DiophFn`) and prove `pow_dioph`, which says exponentiation is Diophantine.
  That is Matiyasevich's number-theoretic step.
  - Missing: the other half of MRDP, that every recursively enumerable set is (exponential)
    Diophantine. This is the Davis–Putnam–Robinson theorem, or equivalently an arithmetization of
    register machines.
  - Missing: any statement tying `Dioph` to `Partrec`, `REPred` or `ComputablePred`. Nothing
    outside these two files mentions `Dioph`.
- **cslib-frontier** proves undecidability (`¬ComputablePred`) for the Post correspondence
  problem, Wang tilings of the plane and the quadrant, Trakhtenbrot's finite
  satisfiability/validity, and representability of relation-algebra atom tables. It also has
  the Turing-machine halting/Rice material. None of these is Diophantine.
- **CSLib** has definitions and execution semantics for URMs (unlimited register machines),
  but no undecidability result and no arithmetization.

## Why no shortcut from an available undecidable problem

The problem is co-r.e.: a counterexample is a finite structure. So any reduction must turn a
halting (or PCP, or tiling) instance into two CQs whose homomorphism counts compare correctly
on *every* finite non-trivial structure. CQ homomorphism counts are monotone, polynomial
quantities. The paper's method, and every earlier one it cites ([6], [8], [12]), compares
polynomials, with a database supplying the valuation.

Encoding an unbounded computation, a PCP solution or a tiling into such a comparison would
mean arithmetizing arbitrarily long sequences in a fixed number of numerical variables. That
is exactly the content of DPR/MRDP that is missing. I know of no published reduction to this
problem, or to its relatives, that avoids Hilbert's 10th problem, and I could not construct
one.

## What a complete proof would need

1. **The undecidability of H10, connected to Mathlib's `ComputablePred`.**
   - Prove that every r.e. set (for example, the domain of `Nat.Partrec.Code.eval c`) is
     Diophantine. Given `pow_dioph`, this means formalizing DPR.
     - One route arithmetizes register machines with the masking relation and Lucas/Kummer
       (as in the Isabelle "Hilbert meets Isabelle" project).
     - Another goes through Minsky machines, FRACTRAN and bounded-quantifier elimination (as
       in the Coq library of undecidability proofs).
     - Either route ran to thousands of lines in those systems.
   - Then derive Fact 46. Write `P(x) = 0` as `P₁(x) = P₂(x)` with natural-coefficient
     polynomials. Then "no solution" holds iff `1 + 2·P₁P₂ ≤ P₁² + P₂²` for all `x`. The coding
     of polynomials must also be shown primitive recursive.
2. **Fact 38** (Appendix D), formalized over a concrete datatype of polynomials as lists of
   monomials, with a computable reduction.
3. **The CQ construction** `Ps, Pb ↦ (βs, βb)`, its primitive recursiveness with respect to
   `Spec.primcodable`, `WellFormed` of the output, and the correctness proof of Section 10.
   - The correctness proof covers Lemma 24 (decomposing homomorphisms by trips), Lemma 26
     (marsification) and Lemmas 39, 40, 44, 45 and 48.
   - These must be restated for the formal `Str` model: every constant is interpreted, there
     is no unique-name assumption, and the domain is `Fin n`.

Item 1 is a large formalization project on its own, independent of this paper. I judged it
impossible to complete here, so I stopped rather than add an axiom or a `sorry`, both of which
are forbidden.

## Fidelity and the paper's proof (sketch, not checked in Lean)

I read `Problem.lean`, `Spec.lean` and their notes against the paper. I found no discrepancy
that would make `MainStatement` false as formalized:

- the Hom-counting semantics, the non-triviality condition `♂ ≠ ♀`, finite structures with
  arbitrary interpretations of the other constants, the `WellFormed` side condition, and the
  `Primcodable` coding all match the paper's setting.

In the parts of the paper's argument I read (Section 10 and Appendices D–G), I found only small,
repairable gaps. None affects the conclusion above:

- **ε ≤ 1** (Section 10.1). The paper assumes `ε ≤ 1` and uses `c ≤ 2` in Section 10.3, where a
  structure that is not very good has `η1 ➋ D ≥ 2`. For larger ε, take `k` copies of `η1` with
  disjoint variables, with `2^k ≥ c`. Such a structure then gives a factor of at least
  `2^k ≥ c`, while very good structures and `mr(DΞ)` still give 1.
- **Typo in Appendix D.** "Ps2 = Ps2 · cN" should read `Ps2 = Ps1 · cN`.
- **The step `Pb = Pb2 − 1`, `Ps = Ps2 − 1` in Appendix D** removes one occurrence of the
  constant monomial `1`. This needs the monomial to occur in both polynomials, which can be
  ensured by first adding `1` to both `Ps0` and `Pb0`. That preserves the equivalence and the
  coefficient condition.

These observations are a paper-level sketch and were not checked in Lean.
