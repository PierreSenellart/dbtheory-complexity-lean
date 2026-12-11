# Report: Proposition 15 (`MainStatement`) not proved

**Verdict: the library lacks something.** The missing result is the negative
solution of Hilbert's tenth problem (the Matiyasevich–Robinson–Davis–Putnam theorem,
MRDP): every recursively enumerable set is Diophantine, or at least the halting
problem reduces to solvability of Diophantine equations. Neither the
DescriptiveComplexity library nor its Mathlib has it. Any proof of `MainStatement`
would have to contain a proof of it (see §3), so a short proof does not exist.

I do **not** claim that `MainStatement` is false, that the paper's result is false,
or that the paper's proof has a gap. As far as I can tell the formalization is
faithful, and the statement is true given MRDP.

`Proof.lean` is unchanged (`theorem main : MainStatement := by sorry`).
`lake build` succeeds with the `sorry` warning, so `scripts/check.sh` does not print
CHECK PASSED.

## 1. What has to be proved

`MainStatement := coRE.Hard (Spec.wellFormed ⊓ Spec.problem)`.
`coRE = RE.compl` (`RecursivelyEnumerable.lean`, `Hierarchy.lean`), and its `Hard`
is cofinal hardness. So the statement says that every problem whose complement is in
RE (`∃SO[new]`-definable) reduces, by a (relativized, ordered) first-order reduction,
to well-formed filter entailment. Equivalently, an RE-hard problem of the library
(CODEHALT, HALT, PCP or FINSAT) has to be FO-reduced to *non*-entailment `F ⊭ G`
of filter formulas over `+`, `·` and the constants `n`.

## 2. The paper's proof

The full version (App. C, proof of Prop. 15) reduces **Hilbert's tenth problem** to
non-entailment. A Diophantine equation `f(x) = g(y)` is flattened into a conjunction
`F` of atoms `i ≈ j + l`, `i ≈ j · l` and `i ≈ n`, one marker per subterm, and
`f = g` has a solution iff `F ∧ (σ(f) ≈ σ(g))` is satisfiable, i.e. iff it does not
entail `⊥`. Undecidability then follows from Matiyasevich's theorem, which the paper
cites and does not prove. This step is correct, and it could be formalized against
the library's encoding (`Spec.encoding`, `faithful`) with a moderate amount of work.
What is missing is the input to the reduction: an RE-hard problem *in the library*
that is Diophantine-shaped.

## 3. Why the missing piece cannot be avoided (argument sketch, not checked in Lean)

1. Assume `MainStatement`. Then `(wellFormed ⊓ problem)ᶜ` is RE-hard. By the library's
   `not_computablePred_of_RE_hard` (`Computability/CodeHalt.lean`), its concrete
   instances are not a `ComputablePred`, and so neither is well-formed filter
   entailment.
2. Conversely, filter entailment reduces computably to Diophantine solvability.
   Take a well-formed instance `⟨k, F, G⟩`. `F ⊭ G` iff some `c ∈ C^k` satisfies
   `F ∧ ¬G`. Guess which of the `k` positions hold numbers. An atom that mentions a
   non-numeric position is false, so each guess leaves a quantifier-free formula of
   `(ℕ, +, ·, n)` over the numeric positions, built from equations with `∧` and `∨`
   and with negation only in front of `G`. Negated equations `s ≠ t` become
   `∃ d, s = t + d + 1 ∨ t = s + d + 1`. Disjunctions are split by DNF into finitely
   many systems, and each system becomes one equation as a sum of squares. So `F ⊭ G`
   iff at least one of finitely many computably produced Diophantine equations has a
   solution in ℕ.
3. So a decision procedure for Hilbert's tenth problem would decide filter
   entailment. Together with (1), `MainStatement` implies that Hilbert's tenth
   problem is undecidable. Any Lean proof of `main` therefore contains, in effect, a
   formal proof of the undecidability of Hilbert's tenth problem: an encoding of
   arbitrary computation into Diophantine equations.

## 4. What is available, and what is missing

* **Mathlib** (`Mathlib/NumberTheory/Dioph.lean`, `PellMatiyasevic.lean`) has
  Diophantine sets and functions (`Dioph`, `DiophFn`), their closure under `∧`, `∨`,
  `∃`, `+`, `·`, `-`, `/`, `%`, `≤`, `<`, `≠`, `∣`, and Matiyasevich's theorem that
  exponentiation is Diophantine (`pow_dioph`). The file's own TODO list says
  *"Finish the solution of Hilbert's tenth problem."* There is no theorem that
  partial recursive functions, Turing machines or register machines are Diophantine.
* **DescriptiveComplexity** has RE (`∃SO[new]`), `mem_RE_iff_rePred`, and the
  RE-complete problems CODEHALT, HALT, PCP and FINSAT, with machinery for FO
  reductions. A search for Diophantine sets, Hilbert's tenth problem, Matiyasevich,
  and counter, register or Minsky machines finds nothing. No problem in the catalog
  is arithmetic in the sense needed.

## 5. What a complete proof would need

Rough plan, if someone wants to do it:

1. **Finish MRDP on top of Mathlib's `pow_dioph`** (the bulk of the work):
   binomial coefficients and factorial are Diophantine (base-`u` digits of
   `(1+u)^n`); the bounded universal quantifier theorem (Davis 1973, §4); then
   `Nat.Partrec` graphs are Diophantine by induction on `Nat.Partrec` (pairing,
   composition, primitive recursion via sequence coding with bounded `∀`, `rfind`
   via bounded `∀`). The Jones–Matiyasevich register-machine arithmetization is an
   alternative route.
2. **Bridge to the library.** For an RE problem `Q`, `mem_RE_iff_rePred` gives an
   `REPred` on concrete instances. Re-encode them as single numbers and apply (1) to
   get a fixed polynomial `p(a, x)` with `Q A ↔ ∃ x, p(code A, x) = 0`.
3. **FO reduction into `Spec.L`.** Draw the fixed flattened polynomial as a
   constant-size formula tree (from tags), and write `code A` in binary as the
   constant of an `i ≈ n` atom on bit positions given by tuples of `A`. The order
   must make `Spec.numOf` agree with the arithmetic code. Then prove `wellFormed`
   and the `problem` semantics of the interpreted structure, e.g. through an
   isomorphism to `Spec.encoding` and `Spec.faithful`.
4. **Paper's translation** (`r(t)` in App. C) from the equation to filter atoms,
   with its correctness induction. This part is routine.

Step 1 alone is a substantial formalization project. Comparable developments
(Coq's undecidability library, Isabelle's AFP entry on Hilbert's tenth problem) run
to many thousands of lines. Steps 2–3 add a heavy FO-interpretation construction.
I judged this out of reach for this task and stopped instead of producing a partial
proof.

## 6. What I checked

* Read `Problem.lean`, `Spec.lean` (statement, notes), the paper's proof (full
  version, App. C), and the library's definitions of `RE`, `coRE`,
  `ComplexityClass.compl`, cofinal hardness, and its computability bridge.
* Confirmed the project builds (`lake build` succeeds; the only issue is the
  `sorry` in `Proof.lean`).
* The arguments in §3 are sketches, not checked in Lean.
