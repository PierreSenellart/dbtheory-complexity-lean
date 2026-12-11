# REPORT: `MainStatement` not proved: the library lacks a coNExpTime-hard problem

## Verdict

**What blocks the proof: the library lacks something.** I believe `MainStatement` is true as
formalized, and the paper's result holds (see the sketch below). The proof cannot be finished in
this setting for one reason. Hardness needs a problem that the library already knows to be NEXP- or
coNEXP-hard under `PolyTimeReducible`, and the library has none. The paper gives no such proof
either: its lower bound only cites ten Cate and Dalmau, *The product homomorphism problem and
applications*, ICDT 2015 [CD15].

`Proof.lean` still has its `sorry`. `scripts/check.sh` does **not** pass.

## Why hardness is blocked

`MainStatement` is `PolyTimeComplete (coNEXP) Spec.enc {i | IsYes i}`. Its hardness half says
that every `A` with `Aᶜ ∈ NEXP enc` reduces in polynomial time to `IsYes`. This hardness must be
built from the library's definitions of Turing machines and `NTIME`. The library offers no starting
point for it:

* **No NEXP-hard problem.** The library's results inventory says so itself
  (`results/arora-barak-2007-exercises.md`, row "2 §9"): *"No NEXP-completeness result exists;
  the deterministic analogue is `BoundedHalting` (EXP-complete)"*. I searched `CslibFrontier/`
  for `PolyTimeHard`/`PolyTimeComplete`. The only hardness results are for NP, coNP, PP, ⊕P,
  US, Mod_kP, C₌P, E and EXP.
* **No tool that reaches exponential size.** I found no exponential tiling problem, no succinct
  Cook–Levin and no succinct circuit SAT (searches for tiling, domino, succinct and NEXP). The
  NP-hardness proofs (`TMSAT`, Cook–Levin) build polynomial-size objects only. Padding cannot
  carry NP-hardness up to NEXP-hardness.

To close the gap, the whole of [CD15]'s lower bound would have to be formalized, roughly:

1. **A NEXP-complete problem.** Bounded acceptance by a nondeterministic machine with a binary
   clock, modelled on `TMSAT`/`BoundedHalting`. This is the most feasible step.
2. **A reduction to the product homomorphism problem.** This would take a computation of the
   library's universal interpreter, running for exponentially many steps, to an exponential
   tiling or an equivalent problem. From there it would go to [CD15]'s product homomorphism
   problem, "is Π Iᵢ → J?", including its gadgets for counters and successors inside direct
   products. Correctness would have to be proved in both directions.
3. **Polynomial-time computability.** Each of these reductions would have to be shown to run in
   polynomial time in the library's multi-tape Turing machine model, with respect to `Spec.enc`.

This work would be an independent formalization project, many thousands of lines long, of a
result that the paper does not prove. I did not attempt it.

## Membership (not blocked, not done)

Membership, i.e. that the complement is in `NEXP Spec.enc`, looks achievable with the library.
`Cslib.Complexity.preimage_pad_mem_NEXP` turns an NP verifier that runs on exponentially padded
inputs into a NEXP machine. The work left is still large: a verifier for the exponential-size
construction below, and proofs that it runs in polynomial time. Since hardness is blocked, I did
not carry it out.

## Argument that `MainStatement` is true (sketch, not checked in Lean except where noted)

1. **The edit distance does not matter for existence.** Edit distances are natural numbers, so
   whenever some candidate exists, one of minimal distance exists. Hence
   `IsYes x ↔ x.WellFormed ∧ ∃ q', x.InL q' ∧ x.FitsBelow q'`. **Checked in Lean:**
   `Problem.existence_iff` in `Proof/Existence.lean`. The file compiles with
   `lake env lean Proof/Existence.lean`; `Proof.lean` does not import it.
2. **Upper bound.** Let P = Π E⁺ with tuple t. Take the empty product (one element, all facts
   over the schema S) when E⁺ is empty. Let π map fresh variables x₁…x_k to t and fix
   everything else. Then q* = ({R(u) : R ∈ S, π(u) ∈ P}, (x₁,…,x_k)) is the most specific CQ in L
   that maps to every positive example. q* is safe whenever q is safe and q → P.
   - A fitting specialization exists iff q maps to every positive example and q* maps to no
     negative example.
   - q* has exponential size. The complement of the problem is therefore "the input is
     ill-formed, or some e⁺ admits no homomorphism from q, or some e⁻ admits one from q*". This
     can be guessed and checked in NEXP.
3. **Lower bound.** Take q = ⟨[], []⟩, the Boolean query with an empty body. Every Boolean q' is
   contained in q, so the instance is a yes-instance iff some Boolean CQ over S fits E.
   **Checked in Lean:** `Problem.boolean_iff` and `Problem.contained_true` in
   `Proof/Existence.lean`.
   - Fitting existence is the complement of the product homomorphism problem. Take
     E⁺ = {I₁,…,I_n} and E⁻ = {J}: some Boolean CQ fits iff Π Iᵢ ↛ J.
   - [CD15] prove that problem NEXP-complete. Its complement therefore reduces to `IsYes` in
     polynomial time, which would give coNEXP-hardness, but only once [CD15]'s theorem is
     available in the library (see above).

## Files

* `Proof.lean`: unchanged; `main` is still `sorry`.
* `Proof/Existence.lean`: the lemmas from items 1 and 3 above, with no `sorry` and no axioms.
