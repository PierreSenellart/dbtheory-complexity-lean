# Report: `MainStatement` (Corollary 4) not proved

**What blocks the proof: the library lacks something.** Mathlib does not have it either.

The paper's proof gets its undecidability from Hilbert's 10th problem. The proof needs the
MRDP (Matiyasevich–Robinson–Davis–Putnam) theorem in a uniform form: the halting problem, or
any RE-complete problem, reduces to the solvability of Diophantine equations or inequalities.
Neither the DescriptiveComplexity library nor its Mathlib dependency contains this theorem, and
it cannot be built in the scope of this task.

I do **not** claim that `MainStatement` is false. I also do not claim that the paper's result or
its proof is wrong. As far as I can tell, the statement as formalized is true, but proving it
depends on that missing foundation.

`Proof.lean` is unchanged and still contains `sorry`, so `scripts/check.sh` does not pass.

## What `MainStatement` requires

`MainStatement := coRE.Hard (Spec.wellFormed ⊓ Spec.problem)`. In this library, hardness is
cofinal. Every problem in coRE (complement of `∃SO[new]`-definable) must reduce to the target
by an (ordered, relativized) **first-order** reduction. In practice that means an FO
reduction from the complement of one of the library's RE-complete problems: `CODEHALT`,
`HALT`, `FINSAT` or `PCP` (see `Computability/CodeHaltComplete.lean` and
`Computability/PcpComplete.lean`). The library offers no other source of coRE-hardness.

## The paper's chain of reductions

Text in `paper/full-version.txt`:

1. **Corollary 4** is Theorem 3 with ε = 1 (lines ~240–243).
2. **Theorem 3** (Section 10) reduces from **Fact 38**, a restricted form of Hilbert's 10th
   problem: "given polynomials P_s, P_b with ¢·Coef(M,P_s) ≤ Coef(M,P_b), does
   c·(1+P_s(Ξ)) ≤ 1+P_b(Ξ) hold for every valuation?"
3. **Fact 38** (Appendix D) is proved from **Fact 46**: "given polynomials P_s′, P_b′, does
   P_s′(Ξ) ≤ P_b′(Ξ) hold for every valuation over ℕ?" This is the standard
   inequality form of Hilbert's 10th problem. The paper does not prove Fact 46; it is
   Matiyasevich's theorem.

## What I checked

- **The library.** I searched it for Hilbert's 10th problem, Diophantine sets, MRDP and
  Matiyasevich (`grep -i "hilbert|diophant|MRDP|matiyasevich"` over `DescriptiveComplexity/`
  and `ROADMAP.md`). Nothing matches. The library's undecidable problems are `CODEHALT`
  (Mathlib's halting problem for `Nat.Partrec.Code`), `HALT`, `FINSAT` and `PCP`. None of
  them is arithmetic.
- **Mathlib.** `Mathlib/NumberTheory/Dioph.lean` and `PellMatiyasevic.lean` define Diophantine
  sets and prove they are closed under the basic operations. They also prove that
  exponentiation is Diophantine (`Dioph.pow_dioph`), which is the Pell-equation half of
  Matiyasevich's work. Mathlib does **not** prove the other half, that every RE set (or the
  graph of `Nat.Partrec.Code.evaln`) is Diophantine. That half needs either bounded universal
  quantifier elimination (Davis–Putnam–Robinson) or a register-machine encoding with
  binomial-coefficient masking (Jones–Matiyasevich). So Hilbert's 10th problem is not
  available as an undecidable problem.
- **A direct reduction.** Could one of the library's RE-complete problems (halting, finite
  satisfiability, PCP) reduce straight to bag containment of CQs? All the known
  undecidability proofs of bag-semantics containment go through Hilbert's 10th problem: [6],
  [8], [12] and this paper. A homomorphism count is a polynomial in the structure, and the
  quantifier over all structures plays the role of the quantifier over valuations. I know of
  no direct encoding from machines or PCP, and inventing one would be new research.

## What a complete proof would need

Each item is a large formalization on its own:

1. **MRDP**, uniformly in the code. There is a fixed polynomial U such that a code `c` halts
   on 0 iff ∃ȳ, U(⌜c⌝, ȳ) = 0. Mathlib has the exponential part; the bounded-∀ or
   register-machine part is missing. Existing formalizations of this step, in Coq and in
   Isabelle, run to several thousand lines.
2. **A first-order reduction from `CODEHALTᶜ` to the inequality form of Hilbert's 10th
   problem.** The code tree is turned into polynomial constraints, for example one fresh
   variable per node, tied to its children by the (Diophantine) pairing function. These are
   combined with U, and the system is put in the form "∀ valuations, P_s ≤ P_b" with
   non-negative coefficients. This looks expressible in FO with a linear order, but writing and
   verifying it as a library interpretation is substantial work.
3. **Appendix D** (Fact 46 ⇒ Fact 38, with ε = 1).
4. **Sections 4–8 and 10 of the paper.** These are the "CQ-ization" machinery (`rep`, `cq`,
   marsification `mr(D_Ξ)`, the trip sets T₁ and T₂^≤, Lemmas 24, 26 and 36, and so on) and both
   directions of Theorem 3. All of them are statements about homomorphism counts
   `Nat.card (Hom φ D)` and would have to be proved against `Problem.Hom`.
5. **Packaging the whole chain as one ordered FO interpretation** into `Spec`'s encoding:
   atom-occurrence elements, positions, and relation, variable and constant indices in binary.
   The interpretation must land in `wellFormed ⊓ problem` and be correct on every finite
   nonempty input.

Item 1 is the missing piece. Items 2–5 are also large, but they need nothing new in principle.

## Why I think the formal statement is true

Assuming MRDP, the reduction above produces, from a code tree, two CQs φ_s and φ_b. The paper's
Theorem 3 (with ε = 1) shows that `(φ_s ∨ φ_s) ≤^nt_∀ φ_b` holds iff the code does not halt.
The steps look first-order definable from the code tree, with dimension 2 or so for squaring
sums. I found nothing in `Problem.lean` or `Spec.lean` that would make the formal statement
differ from the paper's. Non-triviality is ♂ ≠ ♀, and `[φ_s, φ_s]` has value 2·(φ_s ➋ D).
This is a sketch; none of it was checked in Lean.
