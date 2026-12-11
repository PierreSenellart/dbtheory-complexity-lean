# REPORT: `MainStatement` (Corollary 6.4, item 1) was not proved

## Verdict

**Stuck. The statement is out of reach, and most of the reason is something the library lacks.**
I found no reason to think `MainStatement` is false, either as formalized or in the paper.
I believe it is true. The proof stops because the library has nothing for regular languages,
automata, CRPQs, or containment of path queries. Proving the statement would mean building a
very large development from scratch against the library's only EXPSPACE-hard problems. That is
far beyond the scope of this task. `Proof.lean` is unchanged and still contains `sorry`.
`scripts/check.sh` does **not** print CHECK PASSED.

## Why the statement looks true

* The formalization matches the paper. I checked `Problem.lean` and `Spec.lean` against the
  paper:
  * the semantics of CRPQ/UCRPQ satisfaction, containment and equivalence;
  * candidates, with arity and the atom bound;
  * path-width;
  * the token-string encoding and its total parser.
  None of these makes the problem easier than the paper's version. Junk strings in
  `wellFormed q ⊓ problem q` only add instances, and that cannot hurt hardness.
* Hardness is under FO reductions (`≤ʳᶠᵒ[≤]`), which are weaker than the paper's
  polynomial-time reductions. This leaves a real gap in principle. Still, nothing in the reduction below
  looks like it needs more than first-order power with an order. The instances use:
  * a fixed set of letters and variables (constant binary numerals);
  * k = 1;
  * regular expressions of polynomial size, built as unions and concatenations indexed by
    tuples of source elements, written in prefix notation as right combs.
* The paper's argument (Proposition 6.1 → Theorem 6.2) works in the formal model. I checked
  this on paper; it was **not checked in Lean**. In particular, **one reduction handles both
  values of `q`**, so Lemma 6.3 and strong canonization are not needed for the UCRPQ problem:
  * **The instance.** A hard containment instance `x —K→ y ⫅? ⋀ⱼ x —Lⱼ→ y` from
    Proposition 6.1 maps to the Boolean query
    `δ = x₀ —A*→ x₁ ∧ x₁ —K→ x₂ ∧ ⋀ⱼ x₁ —Lⱼ→ x₂ ∧ x₂ —A*→ x₃`, with k = 1.
    Its underlying graph has path-width 1.
  * **CRPQ case.** This is Claims E.1/E.2 of the paper.
  * **UCRPQ case.** Let `Δ` be a union of queries with at most one atom, and suppose `Δ ≡ δ`.
    1. A disjunct with no atoms holds on the empty database, and `δ` does not.
    2. Let `M` be the union of the languages of the disjuncts that are not self-loops. From
       `Δ ⫅ δ`, `M ⊆ A*(⋂Lⱼ)A*`.
    3. By condition (2) of Proposition 6.1, each `Lᵢ` contains a word `vᵢ` with no factor in
       `M`.
    4. Take `u ∈ K`, and the canonical database made of `u` and the `vᵢ` as parallel paths
       from `x₁` to `x₂`. It is acyclic, because no language contains ε.
    5. A self-loop disjunct can hold on this database only through ε, and it would then also
       hold on a one-node database, where `δ` fails.
    6. So some non-loop disjunct matches a factor of one branch. That branch must be `u`, so
       `u ∈ A*(⋂Lⱼ)A*`.

## What blocks the proof

1. **No source problem close to the target.** The library has no regular expressions,
   automata, CRPQs or containment. It has two EXPSPACE-hard problems:
   * `WideCorridor` (`wideCorridor_EXPSPACE_hard`): tiling a corridor whose columns are the
     subsets of the instance, read as binary numbers along `wtLe`. Its first row is described
     at initial-segment addresses (`wtFirst`), and it also has base, start, edge and accepting
     tiles.
   * wide machines in bounded space.

   The library has no bridge from polynomial-time reductions to FO reductions, and no way to
   import Figueira's result.
2. **What a proof would need.** Each of these would have to be formalized from scratch:
   * **(a) Proposition 6.1 itself.** This is Figueira's Lemma 8 plus the paper's "extra tile"
     variation, which the paper proves only by "inspecting" [8]. It would be re-done against
     `WideCorridor`'s exact semantics (`TileData.CorridorTileable`, `WMSetLe`, …). That means:
     * regular expressions of polynomial size for encoding errors, horizontal errors, and
       errors in incrementing an n-bit counter;
     * the n+1 languages `Gⱼ` whose intersection captures vertical errors exactly one row
       apart;
     * the first-row, start, edge and acceptance conditions;
     * a proof that a tiling exists iff some word of `K` has no factor in `⋂ Lⱼ`;
     * conditions (1) and (2) of Proposition 6.1.
   * **(b) An FO interpretation** (`≤ʳᶠᵒ[≤]`) from `wtile` structures to `Spec.Lang` token
     strings. It must:
     * emit all of the above in prefix notation, with binary numerals;
     * output a fixed yes-instance when the input is not well-formed, because the reduction
       lands in the complement of `WideCorridor` (EXPSPACE = coEXPSPACE is available);
     * come with a proof that the interpreted structure `Spells` a string whose `parse` is the
       intended instance. That proof is an order isomorphism between lexicographically
       ordered tuples and positions in a nested `flatMap` of token lists.

     No existing gadget lays out strings like this.
   * **(c) The semantic argument above**, about canonical databases and one-atom (U)CRPQs.
3. **Scale.** For comparison, the library's own proof that `WideCorridor` is EXPSPACE-hard,
   with its supporting `Problems/Wide/` files, is about 100,000 lines. Items (a) and (b) are of
   the same kind (succinct tilings, plus an FO interpretation with a proof that its output is
   correct). I estimate them at tens of thousands of lines. That is a research-scale
   formalization, not something to finish here.

## What I did

* Read `Problem.lean`, `Spec.lean`, their notes, and the paper's proofs of Proposition 6.1,
  Theorem 6.2, Lemma 6.3 and Corollary 6.4. I looked for a flaw that would make
  `MainStatement` false, and found none.
* Went through the library:
  * how EXPSPACE-hardness is defined (`EXPSPACE_hard_of_sopfpDefinable`: every SO(PFP)
    problem must `≤ʳᶠᵒ[≤]`-reduce);
  * its EXPSPACE-hard problems (`WideCorridor`, wide machines);
  * whether it has anything on regular languages (nothing: no file mentions
    `RegularExpression`);
  * whether it has gadgets for emitting strings (the PCP reduction never writes a word as a
    linear order of tokens).
* Worked out the UCRPQ reduction above, which removes the need for Lemma 6.3.
* Stopped before writing Lean, because none of the blocking components is within reach.
  Nothing was added to the project, and `Proof.lean` is unchanged (still `sorry`).
