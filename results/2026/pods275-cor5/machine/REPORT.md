# Report: `theorem main : MainStatement` not completed

**Verdict: the library lacks something.** The paper's proof of Corollary 5 rests on Hilbert's
tenth problem: an undecidable polynomial problem over ℕ, given as Fact 46 of the full
version. Neither Mathlib nor cslib-frontier proves that this problem is undecidable, and
`MainStatement` cannot be proved without it or some other proof that this kind of problem is
undecidable. I found nothing suggesting that `MainStatement` is false as formalized, or that the
paper's result or its proof is wrong. The part of the proof that belongs to Corollary 5 itself is
checked in Lean (see below).

`scripts/check.sh` currently prints `CHECK FAILED: sorry is used`, since `main` in `Proof.lean`
is still `sorry`.

## The proof chain in the paper

1. **Corollary 5** (this statement) follows from **Theorem 3 for ε = 1**: given Boolean CQs
   `βs`, `βb`, is `2·βs ≤nt∀ βb`? This step is the short proof after Corollary 5, with the
   gadgets `αs`, `αb`.
2. **Theorem 3** (Section 10, Appendices E, F, G) follows from **Fact 38**. Its proof uses the
   CQ-ization machinery of Sections 5–6 (planets, trips, Lemmas 24 and 26, very good structures,
   Lemmas 39–45).
3. **Fact 38** (Appendix D) follows from **Fact 46**: "given polynomials `Ps⁰`, `Pb⁰`, does
   `Ps⁰(Ξ) ≤ Pb⁰(Ξ)` hold for every valuation?". This is a standard form of Hilbert's tenth
   problem, which the paper uses without proof.

## What is missing from the libraries

- **Mathlib**: `Mathlib/NumberTheory/Dioph.lean` proves Matiyasevich's step: exponentiation is
  Diophantine (`pow_dioph`). Its module docstring lists "Finish the solution of Hilbert's tenth
  problem" as a TODO. There is no DPRM theorem (every r.e. set is Diophantine), which is what
  connects Diophantine sets to Turing-undecidable sets. So there is no `¬ ComputablePred`
  statement for any Diophantine problem.
- **cslib-frontier**: I searched for Hilbert / Diophantine / Matiyasevich / DPRM and found
  nothing. Its undecidability results cover the halting problem and Rice's theorem, Post's
  correspondence problem, Wang tiling, relation algebras and Trakhtenbrot's theorem. None of
  these is about polynomials or homomorphism counts.

To close the gap one would have to formalize:
- the Davis–Putnam–Robinson part of H10 on top of Mathlib's `pow_dioph`: bounded universal
  quantification and the Diophantine representation of partial recursive functions or machine
  runs;
- the translation of Mathlib's semantic `Poly` into syntactic polynomials;
- Fact 38;
- all of Theorem 3's proof for the `Struct`/`CQ.count` model of `Problem.lean`.

Each of these is a substantial formalization project; the first one alone is the classic
unfinished Mathlib TODO. I did not attempt them. I know of no route to `MainStatement` that
avoids H10: all known undecidability proofs for bag containment ([6], [8], [12] and this paper)
go through it.

## What is checked in Lean

`Proof/Corollary.lean` (imported by `Proof.lean`, built by `lake build`, no `sorry`, axioms
`propext`, `Classical.choice`, `Quot.sound` only) proves

```lean
theorem Proof.main_of_theorem3 (h3 : Proof.Theorem3Eps1) : MainStatement
```

where `Theorem3Eps1 := ¬ ComputablePred Thm3Yes` is the problem of Theorem 3 at ε = 1 for the
same model:

```lean
def Thm3Yes (p : CQ × CQ) : Prop :=
  p.1.ineqs = [] ∧ p.2.ineqs = [] ∧ (Instance.mk p.1 p.2).WellFormed ∧
  ∀ D : Struct, D.const 0 ≠ D.const 1 → 2 * p.1.count D ≤ p.2.count D
```

Here `♂` and `♀` are the constants `0` and `1`. Pairs of CQs use the `Primcodable` instances of
`Spec.lean`.

The proof follows the paper's argument:
- **Reduction.** `γs = βs ∧ αs` and `γb = βb ∧ αb`, with
  `αs = ♂ ≠ ♀ ∧ P(♂) ∧ P(♀) ∧ P(z) ∧ P(z')` and `αb = P(z) ∧ P(z') ∧ z ≠ z'`. The relation
  symbol `P` and the variables `z`, `z'` are fresh: they are computed from a bound on all names
  in the input. The map is proved primitive recursive (`primrec_reduce`).
- **Observation 6** (`count_conj`): counts multiply over conjunctions whose variables are
  disjoint.
- **Counts of the gadgets.** With `n = |P^D|`: `αb ➋ D = n² − n`, and `αs ➋ D = n²` if
  `♂ ≠ ♀ ∧ P(♂) ∧ P(♀)` holds and `0` otherwise (`count_alphaB`, `count_alphaS`).
- **Equivalence** (`bagContained_reduce_iff`): `γs ≤∀ γb` iff `2·βs ≤nt∀ βb`. The paper's (i)
  becomes `n² ≤ 2(n² − n)` for `n ≥ 2`. For (ii), the structure is `D` with its `P`-facts
  replaced by `P(♂)` and `P(♀)`; the `β` counts do not change because `P` is fresh.
- **Input restrictions.** Appending one inequality to each query gives
  "at most one inequality" ⟺ "`βs`, `βb` have none", and the result is well-formed iff the
  input is (`isYes_reduce_iff`).

So the step from Theorem 3 (ε = 1) to Corollary 5 is checked against the exact `MainStatement`.
What remains open is Theorem 3, and below it Hilbert's tenth problem.
