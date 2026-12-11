# REPORT: `main : MainStatement` is not proved

**Category: the library lacks something.** The library has no NEXP-hard (or coNEXP-hard)
problem. The paper's proof needs one: for the hard part, it cites an external
coNExpTime-hardness result.

I found no reason to think `MainStatement` is false. I believe the formal statement is true.
I am also not claiming that the paper's result or its proof is wrong. The proof is blocked
because the hardness half would have to be built from the ground up on the library's
Turing-machine model. That is far more than this task can cover.

`scripts/check.sh` currently prints `CHECK FAILED: sorry is used`. The only `sorry` is the body
of `main`.

## The paper's proof

In the full version, Theorem 5.17(1) (Theorem 5.15(2) of the conference version) is proved in
two sentences:

1. A ⪯^edit-dist-repair for `(q, E)` exists iff some CQ over the symbols of `(q, E)`, with the
   arity of `q`, fits `E` (Theorem 5.9(1): "we can always edit core(q) to arrive at
   core(q′)").
2. "Existence of a fitting CQ for E … is coNExpTime-complete with an unbounded number of
   examples [CD15]". [CD15] is ten Cate and Dalmau, *The product homomorphism problem and
   applications*, ICDT 2015.

## What is proved and checked in Lean

`Proof/RepairExistence.lean` formalizes step 1 for the definitions in `Problem.lean`. It
compiles, and its axioms are only `propext`, `Classical.choice` and `Quot.sound`:

- `Problem.exists_isCoreOf`: every finite example has a core in the sense of `IsCoreOf`. The
  proof takes a subinstance of minimum size that the example maps onto.
- `Problem.exists_perm_map_eq`: two repetition-free lists of the same length are related by a
  permutation of `ℕ`.
- `Problem.exists_editDistLE`: the edit distance between two candidate queries is finite.
- `Problem.isYes_iff`:
  `IsYes inst ↔ inst.WellFormed ∧ ∃ q', inst.IsCandidate q' ∧ q'.Fits inst`.
  For the reverse direction, take a fitting candidate whose edit distance to `q` is smallest
  (via `Nat.find`).

So the formalization of repairs, the edit-distance pre-order, the query language and the input
conventions matches the paper's reduction to fitting existence. This step does not hide a
discrepancy.

## What is missing

`MainStatement` is `PolyTimeComplete (coNEXP) Spec.enc {i | IsYes i}`. Given `isYes_iff`, it
still needs the two halves of [CD15], restated on the library's multitape TMs:

1. **Hardness.** Every problem `A` (over any type, with any encoding) whose complement is in
   `NEXP` must reduce in polynomial time to "well-formed and some CQ fits". The library has no
   problem proved NEXP-hard or coNEXP-hard. I searched `CslibFrontier` for `NEXP`,
   `PolyTimeHard`/`PolyTimeComplete` together with `NTIME`, tiling, domino, succinct and product
   homomorphism.
   - `NEXP` appears only in class definitions, inclusions, padding, and `MIP ⊆ NEXP`.
   - The closest results are `BoundedHalting` (EXP-complete, deterministic) and `TMSAT`
     (NP-complete, unary time bound).
   - A binary-bound version of `TMSAT` would be NEXP-hard by the same argument as
     `BoundedHalting.polyTimeReducible`.

   The real gap is the next step. One must turn an exponentially long run of the library's
   universal interpreter (`Turing.MultiTapeTM.Universal.universal`) into a polynomial-size set
   of examples. The product of the positive examples must map into a negative example exactly
   when the machine accepts. This is a Cook–Levin construction for exponential time, combined
   with the [CD15] encoding of exponential tilings into products of small structures. The
   reduction must also be shown polynomial-time computable in the library's TM framework, with
   the output-length bounds required by `Spec.enc`.

   For scale: the library's polynomial-size Cook–Levin development alone is about 2,300 lines.
   This construction is substantially harder.
2. **Membership.** The complement of `IsYes` must be in `NEXP` under `Spec.enc`. The complement
   holds when the instance is malformed, when safety fails in the product, or when the
   exponential-size product of the positive examples maps homomorphically into some negative
   example. An NTM has to build that product in exponential time and guess and check the
   homomorphism. `preimage_pad_mem_NEXP` (padding plus an NP verifier) is a plausible route.
   It would still need an explicit exponential-time map computing the product, the
   product-homomorphism characterization of fitting, and the safety side condition. None of
   these exist in the library.

The paper's proof relies entirely on [CD15] for both halves. Neither half has a counterpart in
the library, and hardness would require a new NEXP-completeness theory built on the library's
TM model. So I stopped after formalizing the part of the argument that the paper itself
carries out.

## Is `MainStatement` false? (sketch, not checked in Lean)

I checked the points where the formalization could depart from the paper, and found no
counterexample:

- **Repairs.** These reduce correctly to fitting existence: proved above, in Lean.
- **Restricted query language.** Candidates are limited to symbols from the input, the arity
  of `q`, and safe CQs. Remark 3.1 and the [CD15] setting use the same restrictions.
- **Malformed inputs.** These are no-instances, and well-formedness can be checked in
  polynomial time. So it affects neither membership nor hardness.
- **Hardness quantifier.** The definition quantifies over all `α : Type` and all encodings,
  which is the standard generic form. `IsYes` is nontrivial, so hardness is not ruled out
  outright.

## Files

- `Proof/RepairExistence.lean`: the checked lemmas above.
- `Proof.lean`: imports them. `main` remains `sorry`, so the check fails.
- Problem.lean, Spec.lean, their notes and the library are unchanged.
