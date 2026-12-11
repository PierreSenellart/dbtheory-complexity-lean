# REPORT: `MainStatement` (Theorem 5.5, UCRPQ(SRE) minimization is Π^p_2-complete) not proved

## Verdict

**Stuck because of the size of the work, not because of a mathematical obstruction.** I found no
reason to believe that `MainStatement` is false. I found no error in the paper's result or proof
that I could not repair, and the library does not lack any single ingredient that is impossible
to build. The difficulty is scale. A complete proof would need three things:

1. a formal theory of CRPQ expansions, homomorphisms and maximal under-approximations,
   including the pumping and bounding arguments of Lemma 5.3 / Appendix D.1 and Claim 5.6;
2. a Π₂ verifier for this problem, proved polynomial-time on the library's multi-tape Turing
   machines and reading the custom bit encoding `Spec.enc`;
3. a Π₂-hardness reduction. The paper chains [9]'s Π^p_2-hardness of CRPQ(SRE) containment,
   Lemma 6.3 (containment ≤ minimization via canonization) and Lemma E.17 (strong canonization
   for SRE). Starting from the library's Π₂-complete problem `PiSAT 2` (arbitrary QBF matrices,
   `encQBF`), the reduction must be proved correct and polynomial-time on Turing machines,
   with output in `Spec.enc`.

I estimate this at well over ten thousand lines of new Lean, and much of it is research-level
formalization (Appendix D.1, Lemma 6.3, Lemma E.17 and the hardness proof of [9]). I judged that
it could not be completed in this session, so I stopped. `Proof.lean` is unchanged.
`scripts/check.sh` currently prints `CHECK FAILED: sorry is used`. The project otherwise builds.

So the category is: **genuinely stuck (infeasible scope)**. None of the four "cannot be
proved" categories applies, for the reasons given below.

## What I checked

### Faithfulness of the formalization (no counterexample found)

I read `Problem.lean`, `Spec.lean`, both NOTES files, the paper's Section 5.3 and Section 6.2,
and the library's `PiPComplete` (`PH/Reduction.lean`). I looked for ways in which `MainStatement`
could be false while the paper's theorem holds. I found none.

- **Semantics.** The semantics (finite databases `Fin N`, partial assignments on `vars(γ)`, the
  explicit arity, edge labels in `A`) agree with the paper. Containment via expansions is
  unaffected by the choice of finite databases.
- **Edge cases.** I checked these by hand, not in Lean, and none of them breaks membership or
  hardness:
  - the empty database;
  - 0-atom disjuncts;
  - arity-0 queries;
  - an empty alphabet (then Γ has no atoms);
  - ill-formed inputs, which are no-instances and can be detected in polynomial time;
  - `k` in binary: if `k` ≥ the maximal number of atoms of Γ, the instance is trivially a
    yes-instance (take Δ = Γ, with each SRE converted to a `RegularExpression`).
- **Δ given by regular expressions.** Δ uses `RegularExpression ℕ` over `A`. This ranges over
  all regular languages, so the existential over Δ is the paper's.
- **Hardness quantifies over all Π₂ problems and all encodings.** This reduces to giving one
  polynomial-time reduction from `Cslib.Complexity.PiSAT 2`, which the library proves
  `PiPComplete 2 encQBF` (`PiSAT_piPComplete`), via `PolyTimeHard.trans`.

### The paper's argument (no unrepairable gap found)

- **Claim 5.6 (small counterexamples).** I re-derived the pumping argument; it is correct. In a
  long `a^{m-1}` block, at most `‖δ‖_at` edges are images of single-letter atoms. Some other edge
  can therefore be subdivided, in ξ′ and in the preimage expansions of `a⁺` / `A*` atoms.
  Concatenated languages in Δ_App are handled by splitting them into atoms, which keeps
  everything polynomial because `k` may be assumed at most `‖Γ‖_at`.
- **Membership (Lemma 5.3 + footnote 13).** A Π₂ algorithm of the following shape is sound and
  complete:
  - for every polynomial-size expansion ξ of Γ,
  - there exist a refinement ρ of some γ ∈ Γ with bounded refinement length, a CRPQ η, a
    homomorphism ρ → η, a contraction α of η with at most `k` atoms, and a witness that
    ξ ⫅ α.

  All of these are checkable in polynomial time. Completeness needs the two bounding steps of
  Appendix D.1 (contraction length, then refinement length). I did not find a gap there, but
  I did not check Appendix D.1 line by line.
- **Hardness.** I did not verify the appendix proofs of Lemma 6.3 / E.17 or [9] in detail; the
  paper relies on them.

## What I tried, and where it stopped

1. **Inventory of the library.**
   - `PiSAT 2` is Π₂-complete. Its matrix is an arbitrary quantifier-free formula, so a
     reduction must handle arbitrary formulas, for example through a Tseitin step absorbed
     into the ∃ block.
   - `PolyTimeReducible.mem_PiP` and `mem_PiP_of_forall_length` / `mem_SigmaP_of_exists_length`
     exist for building Π₂ verifiers.
   - `fun_prop` / `polytime` certify list programs (see `Clique.lean`).
   - There is no CRPQ or graph-query theory, and no bridge between the custom encoding
     `Spec.enc` and the library's `enc_structure` encodings. Every machine-level statement
     (the verifier's input, the reduction's output) would first need a polynomial-time
     translation between `Spec.enc` bit strings and a library encoding, proved by hand.
2. **Looking for a cheaper hardness proof than the paper's chain.** All of the following are
   paper-and-pencil sketches, not checked in Lean.
   - **`k = 0`.** Trivial and useless: Boolean Γ with atoms is then equivalent to "true" or
     "false" only in degenerate cases.
   - **`k = 1`, Boolean, Γ = δ₁ ∧ δ₂ with δ₁ a single SRE atom.**
     - The lower-bound side is easy. If Δ ≡ Γ uses only 1-atom CRPQs and D ⊨ Γ, then the
       unfolding of a single walk of D satisfies Γ. A counterexample database D, together with
       a marker letter used only in δ₁, rules this out.
     - The source problem is the obstacle. It would have to be the containment "single path ⫅
       δ₂", and I believe this is only coNP. My reason is that evaluating a CRPQ(SRE) on a
       labelled directed path appears to be a CSP with min-closed constraints, and hence
       polynomial. So it cannot carry Π₂-hardness.
   - **General `k` with one distinct marker letter per atom of δ₁, and δ₁ oriented
     bipartitely** (every variable a source or a sink).
     - The counting lower bound becomes elementary. No directed walk of an expansion carries
       two markers, so any Δ ≡ δ₁ ∧ δ₂ needs at least `‖δ₁‖_at + 1` atoms when δ₁ ⫅̸ δ₂.
     - But the marker-free part of the expansions then splits into stars of directed paths.
       Homomorphisms into such stars appear to be decidable in polynomial time, so the
       containment again loses its Π₂-hardness.

     Reconciling rigidity (needed for the atom-count lower bound) with expressiveness (needed
     for NP-hardness of the inner ∃) is exactly what the paper's canonization machinery
     (Lemma 6.3, E.17) and [9] do. Formalizing that is the bulk of the hardness half.
3. **Scope estimate, which led to stopping.** Each line is a rough estimate in new Lean, before
   any polynomial-time proofs except where stated.

   | Component | Estimate |
   |---|---|
   | (a) Query theory: expansions, homomorphisms, containment via expansions, canonical databases, contractions, refinements | ~2–3k lines |
   | (b) Membership correctness: Appendix D.1 bounding + Claim 5.6 | ~4–8k lines |
   | (c) Polynomial-time verifier, including parsing certificates and `Spec.enc` | ~3–5k lines |
   | (d) Hardness reduction and its correctness proof | ~4–8k lines |
   | (e) Polynomial-time proof of the reduction, including output in `Spec.enc` | ~2–3k lines |

   None of these is blocked in principle. Together they are far beyond what I could complete
   and check here.

## Status of files

- `Proof.lean`: unchanged (`theorem main : MainStatement := by sorry`).
- No auxiliary files were added.
- No frozen file was modified.
