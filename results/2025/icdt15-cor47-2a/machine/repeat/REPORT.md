# Report: `MainStatement` (Corollary 4.7(2), first sentence) was not proved

**Blocker: the library lacks something.** cslib-frontier has no NEXP-hardness result of any kind:
no NEXP-complete problem, no "succinct" or exponential-scale Cook–Levin, and no exponential
tiling. The hardness half of `MainStatement` needs exactly that. Its only source in the paper is a
citation to another paper, so there is no proof in this paper to follow.

I believe `MainStatement` is **true as formalized**. I did not find a counterexample, and I do
not claim that the paper is wrong. `Proof.lean` is unchanged (it still contains `sorry`), so
`scripts/check.sh` does not pass.

## What `MainStatement` requires

`PolyTimeComplete @NEXP Spec.enc {i | IsYes i}` is a conjunction of two claims.

1. **Membership**: `{i | IsYes i} ∈ NEXP Spec.enc`. A nondeterministic multi-tape Turing machine
   in the library's model must decide the problem in time `O(2^(n^k))`.
2. **Hardness**: for *every* type `α`, every encoding `enc : α ↪ List Bool` and every
   `A ∈ NEXP enc`, there must be a reduction `f : α → Instance` that a Turing machine computes in
   polynomial time (`ComputableInPolyTime f enc Spec.enc`).

## Why hardness cannot be built on the library

- **No NEXP-complete problem exists.** The library's own results inventory says so
  (`results/arora-barak-2007-exercises.md`, row "2 §9"): *"No NEXP-completeness result exists;
  the deterministic analogue is `BoundedHalting` (EXP-complete)."* A search of `CslibFrontier/`
  for NEXP finds only:
  - upper bounds: `MIP_subset_NEXP` and the padding lemmas;
  - inclusions between classes;
  - conditional collapses (`EXP_eq_NEXP_of_P_eq_NP`, `EXP_eq_NEXP_of_tally`, and the
    Murray–Williams consequences).

  Nothing proves that any problem is NEXP-hard. NEXP ⊆ MIP and the scaled-up PCP theorem, which
  would need the same kind of machinery, are listed as open (issue #892).
- **The paper's proof is a citation.** Corollary 4.7(2) is proved in one sentence: "By
  Theorem 4.4 … follow immediately from analogous complexity results for the … verification
  problem for most-specific fitting CQs [CDFL23]." Only the step through Theorem 4.4 can be taken
  from this paper.

  The NEXP-hardness itself is in ten Cate, Dalmau, Funk and Lutz (PODS 2023), which is not in
  `paper/`. As far as I know, it rests on the NEXP-hardness of the product homomorphism problem
  (ten Cate and Dalmau, ICDT 2015). That proof is a reduction from exponential tiling, which in
  turn comes from exponential-time nondeterministic Turing machines.
- **Building this would be a very large development.** Each of the following parts would have
  to be written from scratch:
  1. A generic NEXP-complete problem, for example nondeterministic bounded acceptance with a
     binary clock, and its hardness for every `A ∈ NEXP enc`. This is the nondeterministic
     analogue of `BoundedHalting`, which is the only part with a close model in the library.
  2. A reduction from that problem to exponential tiling: an exponential-size computation
     tableau of the library's universal machine, described by polynomially many local
     constraints.
  3. The product gadgets: polynomial-size examples `I₁, …, I_m` whose direct product contains a
     grid of exponential size, and a target instance `J`, such that `Π Iᵢ → J` if and only if a
     tiling exists. The extra components that make the candidate CQ fit every example must not
     break the product.
  4. For steps 1–3, a proof that each map is computed by a library Turing machine in polynomial
     time, including writing out `Spec.enc` with the facts sorted. Each step also needs a proof
     of its correctness.

  None of this is mathematics from the paper under study. I judged that it could not be
  completed in this task, so I stopped instead of committing partial Lean code for it.

## Arguments checked by hand (sketches, not checked in Lean)

These arguments support my belief that the formal statement is true, and they show what a full
proof would have to do.

- **The yes-instances, rewritten.** Fix a well-formed instance `(q, E⁺, q')`. Let
  `P = e_q × Π_{e ∈ E⁺} e` be the direct product of the canonical example of `q` and the positive
  examples.
  - With positive examples only, `q ⊆ q''` makes `[[q]] ⊕ [[q'']] = [[q'']] \ [[q]]`. So
    `q'' ≺^cod_q q'` means `q'' ⊊ q'` (Proposition 4.2).
  - `q'` fits `E⁺` and satisfies `q ⊆ q'` if and only if `e_{q'} → P`, mapping the head to the
    product tuple.
  - Suppose every component of the product tuple lies in `adom(P)`. Then the canonical CQ
    `q_P` is safe and uses only relation symbols of `q`, so `q_P ∈ L`. In that case `IsYes`
    holds if and only if:
    - the instance is well-formed;
    - `q'` is in `L`;
    - `e_{q'} → P`;
    - `P → e_{q'}`.
  - Otherwise, when the arity is at least 1, no safe CQ fits, and the instance is a
    no-instance.

  The unbounded arity of the formal problem does not affect this. Neither does the semantic
  quantification over all ℕ-valued instances (Problem.NOTES.md, choice 5).
- **Membership in NEXP.** Write `n` for the input size. `P` has at most `2^n` elements and at
  most `2^n` facts per relation symbol. Guess a homomorphism `P → e_{q'}` and check it in
  exponential time. The remaining conditions are in NP.

  The library has tools for this half: `preimage_pad_mem_NEXP` and `preimage_mem_NTIME_of_mem_NP`
  in `Classes/MIP/NEXP.lean`, and NP guess-and-verify. Even so, a polynomial-time verifier on
  padded inputs would still have to be written and proved for product construction and
  homomorphism checking. Membership alone would not prove `MainStatement`, so I did not start it.
- **From most-specific fitting CQs to this problem** (Theorem 4.4(2)). `q` is a most-specific
  fitting CQ for `E⁺` if and only if `q` is a ⪯^cod-generalization for `(q⊥, E⁺)`. Here `q⊥` has
  one variable, which is put in every head position and in every argument of an atom `R(x,…,x)`,
  one for each relation symbol of the input. With an empty schema and positive arity, `q⊥` is
  not safe; the reduction would send such inputs to a fixed no-instance.

  So the map `(E⁺, q) ↦ (q⊥, E⁺, q)` would carry the hardness of [CDFL23] over to `IsYes`. It is
  polynomial-time and preserves well-formedness. Everything upstream of it, items 1–4 above, is
  what is missing.

## Where progress stopped

I read the statement files, the notes, and the paper's Section 4.1 together with Corollary 4.7
and its proof. I then surveyed the library:
- the definitions of `NEXP`, `PolyTimeComplete` and `PolyTimeReducible`;
- `BoundedHalting` and `TMSAT`;
- the padding and MIP ⊆ NEXP modules;
- the results inventory.

I wrote no Lean beyond the existing stub.
