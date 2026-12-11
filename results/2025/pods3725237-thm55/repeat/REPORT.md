# Report: `MainStatement` (Theorem 5.5, UCRPQ(SRE) minimization is Π^p_2-complete) not proved

**Outcome: I am stopping because I am stuck. The obstacle is how much would have to be built,
together with gaps in the paper's proof. I am not claiming the statement is false.**
`Proof.lean` is unchanged (`main` is still `sorry`), so `scripts/check.sh` does not pass.

## Is `MainStatement` true as formalized?

I found no mismatch between `Problem.lean`/`Spec.lean` and the paper's statement (footnote 12).
I checked these points:

* the input Γ is restricted to SREs, while Δ ranges over arbitrary regular expressions over `A`;
* equivalence is over finite databases over `A`;
* the arity is explicit and the empty union is handled;
* `k` is in binary but is capped by the number of atoms in the encoding;
* every structure satisfying `wfSentence` reads back as an instance whose size is polynomial in
  the structure.

The library has what the statement needs at the top level:

* `PiP 2` and `ComplexityClass.Complete`;
* `QBFPi_complete`, which gives a complete problem to reduce from;
* `hard_piP_succ_iff`: hardness is shown by `≤ʳᶠᵒ[≤]` reductions from every `PiSODefinable 2` problem.

So I believe `MainStatement` holds if the paper's theorem holds. I have **not** found a
counterexample, and I have **not** proved anything about this in Lean.

## Why I stopped

### 1. Membership: `wellFormed ⊓ problem ∈ PiP 2`

The upper bound in the paper (proof of Thm 5.5) combines four ingredients:

* **Proposition 5.2**: maximal under-approximations App∞_C(Γ).
* **Lemma 5.3**: App is equivalent to an exponential union of polynomial-size CRPQs, each
  certified by an explicit approximation ⟨ρ, η, α, h, orig, contr⟩. Its proof has two pumping
  arguments, one of them deferred to Appendix D.1.
* **Claim 5.6**: a small-counterexample property, proved by another pumping argument.
* **[9, Theorem 4.2]**, from a different paper: the NP test for ξ ⫅ App.

None of this theory exists in the library or in Mathlib. That covers expansions, refinements,
contractions, homomorphisms of CRPQs, and canonical databases. It would all have to be
formalized from scratch.

After that, the condition "∀ small expansion ξ of some γ ∈ Γ, ∃ explicit approximation α with
ξ ⫅ α" would have to be written as a Π¹₂ sentence over `Spec.L`, where:

* letters and variables are binary names written on the ruler;
* output tuples and SRE factors are indexed by ruler ranks;
* the polynomial-size objects (ξ, ρ, η, the homomorphisms) are guessed as relations of
  arity ≥ 2.

Its semantics would then have to be proved equal to `Spec.problem` on well-formed structures.
The library's other route to membership, an LFP reduction to `QBFPi 2` or `ATMAccept`, is no
simpler. This is a large multi-month formalization, far beyond what I could complete here.

### 2. Hardness: an FO reduction from every Π¹₂-definable problem

The paper's lower bound (Corollary 6.4(3), proof on p. 36 of the full version) is a chain of
three steps:

* **Π^p_2-hardness of Boolean containment for CRPQ(SRE)**, cited from [9, Theorem 4.2]
  (Figueira et al., KR 2020). This paper does not prove it, so the reduction from ∀∃-SAT would
  have to be reconstructed and proved without the paper's guidance.
* **Lemma 6.3, UCRPQ variant.** It relies on the segment and canonical-database machinery
  (Corollary B.4, Proposition 3.6, the strong-onto axioms). The UCRPQ case is only sketched:
  "the same proof as in the case of CRPQs apply".
* **Lemma E.17**: strong canonization for CRPQ(SRE).

I found two gaps in how this chain is written.

**(a) Lemma E.17 as written does not handle sum factors.** The proof says: "We then refine in
γ₁′ each atom so that each atom is either labelled by a or a⁺". An atom whose SRE contains a
sum a₁+⋯+aₘ with m ≥ 2 cannot be refined this way into a *single* equivalent CRPQ.

* Concrete case: γ₁() = x −(a+b)→ y.
* γ₁ is equivalent to (x −a→ y) ∨ (x −b→ y).
* Neither disjunct alone is equivalent to γ₁, and no CRPQ whose atoms are labelled only by
  letters or c⁺ is equivalent to γ₁.

This argument is a paper sketch, not checked in Lean. The lemma, and hence Corollary 6.4(3),
goes through only if the containment hardness of [9] already holds when γ₁ uses only atoms
labelled a and a⁺. I could not check that against [9], which is not in `paper/`. If it does
not hold, Lemma E.17 would need another proof.

**(b) The paper's reductions are polynomial-time, not first-order.** Lemma E.17 removes locally
redundant atoms one at a time, iteratively; footnote 16 says they cannot be removed all at
once. Lemma 6.3 is stated with a canonization oracle. The library's `Hard` requires
`≤ʳᶠᵒ[≤]` reductions. So the hardness proof cannot follow the paper's chain directly. A direct
first-order reduction from ∀∃-SAT would have to be designed, producing a γ₁ with no locally
redundant atoms by construction and writing every fresh letter ▽ₓ and variable by a binary name
on the ruler. One-hot names 2^i would make the bits FO(≤)-definable.

Its correctness would still need the hard direction of Lemma 6.3. That direction says: if
δ₁ ∧ δ₂ (disjoint conjunction) is equivalent to *some* UCRPQ, with arbitrary regular languages
and at most ‖δ₁‖_at atoms per disjunct, then δ₁ ⫅ δ₂. It is a lower bound over all UCRPQs, and
it needs the segment theory.

## What I did

* Read `Problem.lean`, `Spec.lean`, both NOTES files, the library README, and the library's
  hierarchy and QBF API: `PiP`, `hard_piP_succ_iff`, `QBFPi_complete`,
  `mem_piP_of_lfpReduction`.
* Read the paper's Sections 2 and 5, Theorem 5.5 and Claim 5.6, Lemma 6.3, Corollary 6.4, and
  Appendix E.4 (Lemmas E.14 and E.17, and the proof of Corollary 6.4).
* Planned the two halves described above. I wrote no Lean, because neither half could be
  finished here and partial definitions would not change the outcome of `check.sh`.

## Summary of blockers

1. **Main blocker: scale.** Both membership and hardness need a large body of CRPQ theory that
   is absent from the library and from Mathlib. They also need second-order and first-order
   encodings into `Spec`'s binary/ruler vocabulary.
2. **Gaps in the paper's proof that I could not repair here.**
   * Hardness depends on an external result, [9, Thm 4.2], that the paper does not prove.
   * Lemma E.17's refinement step fails for SRE sum factors, as shown in (a).
   * The UCRPQ case of Lemma 6.3 is only sketched.
   * The reductions are polynomial-time with iteration, so the first-order reductions the
     library requires would have to be designed anew.

No claim of falsity is made. The counterexample in (a) shows a step of the paper's proof is
wrong; it does not refute the theorem. It is a paper sketch, not checked in Lean.
