# Report: `theorem main : MainStatement` was not proved

## Verdict

**What blocks the proof: the library lacks something.** Neither the DescriptiveComplexity
library nor Mathlib has the unsolvability of Hilbert's tenth problem (the
Davis–Putnam–Robinson–Matiyasevich (MRDP) theorem, "every recursively enumerable set is
Diophantine"). Any proof of `MainStatement` needs it, or an equivalent result.

* I believe `MainStatement` is **true** as formalized. I found no defect in `Problem.lean` or
  `Spec.lean` that would make it false (see the last section).
* The paper's result holds, and its proof (full version, App. C) is correct. That proof
  reduces from Hilbert's tenth problem and uses its unsolvability as a black box ("Let f = g be
  a Diophantine equation …; hence F ⊨ G iff f = g has no solution over ℕ"). This step is
  exactly what is missing from the formal libraries.

`Proof.lean` is left unchanged (it still contains `sorry`), so `scripts/check.sh` does not
print `CHECK PASSED`.

## Why the missing piece can't be avoided (argument sketch, not checked in Lean)

Write `X := Spec.wellFormed ⊓ Spec.problem`.

1. `coRE = RE.compl` is built with `ComplexityClass.ofMem`, so `coRE.Hard X` is cofinal
   hardness. Every member of co-RE reduces to `X` by a relativized ordered reduction
   (`≤ʳᶠᵒ[≤]`). `CODEHALTᶜ` is in co-RE, because `codehalt_mem_RE` gives `CODEHALT ∈ RE`
   (`mem_coRE_iff` together with `compl_compl`). So `CODEHALTᶜ ≤ʳᶠᵒ[≤] X`.
2. Such a reduction is a computable many-one reduction of the induced sets of concrete
   instances (`not_computablePred_of_relOrderedReduction`). `CODEHALT`, and so also its
   complement, is undecidable (`not_computablePred_codehalt`). So `X` is undecidable, and
   hence so is `Xᶜ`: no algorithm decides, on well-formed instances, whether `F ⊭ G`.
3. On an instance `⟨k, F, G⟩`, `F ⊭ G` says that some tuple `c ∈ C^k` satisfies `F ∧ ¬G`.
   Positions that hold a non-numeric constant `Const.other j` make every atom that mentions
   them false. So this is a finite disjunction, over the subsets of positions that hold
   numbers, of existential sentences over `(ℕ, +, ·, constants)`. These are built from
   equations and disequations. Such a sentence computably becomes a single Diophantine
   equation, using `a ≠ b ⇔ ∃z. a = b + z + 1 ∨ b = a + z + 1` and `p = 0 ∨ q = 0 ⇔ p·q = 0`.
4. So `MainStatement` implies, given only facts already in the library, that solvability of
   Diophantine equations over ℕ is undecidable. That is the negative answer to Hilbert's
   tenth problem.

So any proof of `MainStatement` has to establish the unsolvability of Hilbert's tenth problem
along the way. The paper's route through the Diophantine equation is not optional.

## What the libraries provide, and what they don't

* **Mathlib** (`Mathlib/NumberTheory/Dioph.lean`, `PellMatiyasevic.lean`) defines Diophantine
  sets and functions (`Dioph`, `DiophFn`). It proves the closure properties and Matiyasevich's
  key step, that exponentiation is Diophantine (`pow_dioph`). Its TODO list says
  *"Finish the solution of Hilbert's tenth problem."* Mathlib proves no link from
  `REPred` / `Partrec` / `Nat.Partrec.Code` to `Dioph`.
* **DescriptiveComplexity** proves RE-hardness for FINSAT, CODEHALT, HALT and PCP. CODEHALT is
  the pivot (`orderedReduction_codehalt`). Its hardness proof deliberately avoids simulating a
  machine: the target instance is itself a `Nat.Partrec.Code`, and Mathlib's
  `Nat.Partrec.Code.exists_code` supplies the procedure. That trick does not carry over to an
  arithmetic target. Nothing in the library mentions Diophantine sets.

## What a complete proof would need

1. **MRDP, or at least one RE-hard set shown to be Diophantine.** Starting from `pow_dioph`,
   this needs Davis's bounded-universal-quantifier elimination plus a Diophantine definition
   of the graph of `Nat.Partrec.Code.evaln`, which goes through sequence coding of primitive
   recursion. The alternative is the Jones–Matiyasevich arithmetization of register machines
   with digit-wise masking via Lucas' theorem, plus a translation from a library RE-complete
   problem to register machines. Existing formalizations in Coq/Rocq and Isabelle were
   multi-person projects of several thousand lines.
2. **A first-order interpretation into `Spec.L`.** One workable design:
   * Lay out the binary code of the source instance (for example FINSAT or another `REPred`
     problem, as in `CodeHalt/Hardness/Value.lean`) as the constant `n` of a single atom
     `1 ≈ n`. Its bits sit on positions given by tuples, in the lexicographic order induced by
     the linear order.
   * Take a fixed formula `F` from the paper's translation `r(·)` of a fixed universal
     Diophantine polynomial `P(n, x) = 0`, and set `G = ⊥`.
   * Choose markers that are powers of two, so each marker has a single 1-bit.
   * Prove the result well-formed (`wfSentence`) and compute its `Accepts` through `Nat.card`,
     `rank`, `numOf`, `eval` and `inRange`. This is comparable to the library's
     `CodeHalt/Hardness/{Value,Interp,Draw}.lean` (about 1,700 lines).
3. **The paper's translation `r(·)` and its correctness lemma.** This part is routine and
   small compared with steps 1–2.

Step 1 is the obstacle. It is a large formalization project in its own right (completing
Hilbert's tenth problem in Mathlib), well beyond the scope of this task. I attempted no part
of it in Lean.

## Notes on the formalization (no defect found)

* The non-numeric constants (`Const.other`) do not break the paper's reduction. In
  `F = r(f) ∧ r(g) ∧ (f ≈ g + 0) ∧ (σ(0) ≈ 0)`, every position that an atom mentions must hold
  a number, and positions that no atom mentions are unconstrained. So `F` is satisfiable in
  `C^k` iff `f = g` has a solution in ℕ.
* Writing markers and constants in binary is no obstacle: markers can be chosen as distinct
  powers of two, which is first-order definable on ordered positions.
* What I checked: I read `Problem.lean`, `Spec.lean`, both notes files, the paper's proof, the
  library's `RecursivelyEnumerable.lean`, `Hierarchy.lean` (`ComplexityClass.compl`) and
  `Computability/{CodeHalt,CodeHaltComplete}.lean`, and the CODEHALT hardness files. I also
  checked Mathlib's `Dioph.lean`. The argument above is a paper sketch, not machine-checked.
