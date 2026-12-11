# REPORT: `MainStatement` (Corollary 6.4, item 1) not proved

**Status: stopped because of what the proof needs, not because of a counterexample.**
`Proof.lean` is left as it was given (`theorem main : MainStatement := by sorry`), so
`scripts/check.sh` does not print CHECK PASSED. I added no files.

## Which block applies

1. **The library lacks something.** This is the main reason. The library's only
   EXPSPACE-hard problems are wide machine acceptance in bounded space and the wide corridor
   tiling (`DescriptiveComplexity.wideCorridor_EXPSPACE_hard`). It has nothing about regular
   expressions, CRPQs or regular-language containment. It also has no reduction whose target is
   a token string like the one `Spec.lean` uses: a linearly ordered structure whose positions
   spell binary numbers and prefix-notation regular expressions.
2. **The paper's proof has a gap for our purpose.** Item 1 is derived (Appendix E,
   Lemma 6.3 / Theorem 6.2) from the EXPSPACE-hardness of containment of Boolean CRPQs,
   `x —K→ y  ⫅?  ⋀ⱼ x —Lⱼ→ y`. That result is Proposition 6.1, a "variation on [8, Lemma 8]"
   (Figueira). The paper only says how to modify that reduction; it does not give it. The
   reduction from exponential-width tiling to regular expressions is in the cited paper. So
   most of the mathematics is not in the source, and it would have to be rebuilt.

**I do not claim that `MainStatement` is false.** I see no reason to believe it is. As far as
I can tell, the formal problem is faithful to the paper. The reductions involved look
expressible in first-order logic, given the order that `≤ʳᶠᵒ[≤]` provides (see the plan
below). I stopped because of scale, not because I found an obstruction.

## What a complete proof requires (the plan I worked out)

`EXPSPACE.Hard (wellFormed q ⊓ problem q)` for both values of `q` would follow from one
reduction `WideCorridorᶜ ≤ʳᶠᵒ[≤] wellFormed q ⊓ problem q`. Composing it with
`wideCorridor_EXPSPACE_hard` and `EXPSPACE_eq_coEXPSPACE` gives the result. The pieces:

### (a) Minimization step, from the paper's Theorem 6.2: moderate size, checked on paper only

Map a containment instance `(K, L₁…L_p)` to:

* the single-disjunct query `δ = 0 —A*→ 1 ∧ 1 —K→ 2 ∧ ⋀ⱼ 1 —Lⱼ→ 2 ∧ 2 —A*→ 3`;
* the bound `k = 1`.

The bound is written as a single `kUnit`, since `cappedBound = min 1 size = 1`.

**Path-width.** `δ` has path-width ≤ 1 in the sense of `Problem.PathWidthAtMost`. The bags
`{0,1}, {1,2}, {2,3}` work: parallel edges do not matter.

**Correctness, CRPQ case.** This is Claims E.1/E.2. They need:

* no language contains `ε` or is empty;
* the paper's condition (2): no `i` with `A*LᵢA* = A*(⋂ⱼLⱼ)A*`.

**Correctness, UCRPQ case.** I checked on paper that the same instance works. Let
`Δ = ⋃ᵢ ζᵢ ≡ δ`, with at most one atom per disjunct.

* Every `ζᵢ ⫅ δ`. So no `ζᵢ` has zero atoms, and no `ζᵢ` is a self-loop whose language
  contains `ε`. Either would hold on a one-node, edgeless database, where `δ` fails.
* Every remaining `ζᵢ` is `x —Mᵢ→ y` with `Mᵢ ⊆ A*(⋂L)A*`.
* Condition (2) gives, for each `j`, a word `vⱼ ∈ Lⱼ` with no factor in `⋂L`. Then `vⱼ`
  has no factor in any `Mᵢ`.
* For `u ∈ K`, the canonical database of `δ` built from `u` and the `vⱼ`, with the `A*`
  atoms expanded to `ε`, satisfies some `ζᵢ`. Every path in it is a factor of `u` or of a
  `vⱼ`. So `u ∈ A*MᵢA* ⊆ A*(⋂L)A*`.

### (b) EXPSPACE-hardness of containment, from Prop. 6.1 / [8, Lemma 8]: large, not in the paper

The reduction would be from the wide corridor of `Problems/Wide/Corridor.lean`:

* columns are the subsets of the digit elements, ordered as binary numbers (`WMSetLe`);
* the bottom row is described through `WMFileSeg`;
* the two edge columns carry `ledge`/`redge` tiles;
* the height is unbounded, and the top row must hold an accepting tile.

Rows are encoded as `$`-separated sequences of cells `# b₁…b_n t`.

* `K` is the shape language. It also handles the start, first-row, edge and accept
  conditions that a polynomial-size regular expression can check.
* `F` is the set of local errors: wrong counter at the start or end of a row, a counter that
  does not increment between neighbours, a horizontal incompatibility.
* `L₀ = V ∪ F` and `Lᵢ = Bᵢ ∪ F` (`1 ≤ i ≤ n`), where:
  * `V` is a factor from one cell to another, with exactly one `$` between them and
    vertically incompatible tiles;
  * `Bᵢ` is a factor whose first and last cells agree on bit `i`.
* Then `⋂ⱼLⱼ = (V ∩ ⋂ᵢBᵢ) ∪ F`, and `K ⫅ A*(⋂L)A*` holds iff there is no corridor tiling.

Conditions (1) and (2) must be checked for every instance, including `n = 0, 1`. This needs
care, for example extra letters that are vertically incompatible with everything, and a
dummy component. The paper's own fix assumes `n > 1` and changes the tile system.

Both directions need proofs about words that encode tilings of width `2ⁿ`. These proofs are
in neither the paper nor the library.

### (c) The first-order interpretation into token strings: large, nothing to reuse in the library

The output must be a structure that `Spells` exactly `toks I` for the instance `I`
computed from the source structure:

* positions are tagged tuples, in lexicographic order, cut down by domain formulas;
* each position carries exactly one token, given by a formula.

Letters and variables are binary numbers here. They can be chosen FO-friendly. For example,
naming the `j`-th tile letter `2^(j+c) − 1` makes its digits a run of `d1` tokens whose
length is a rank in the order. The regular expressions of (b) must be emitted in prefix
notation, with nested `plus`/`comp` chains.

To use these outputs in the reduction's correctness proof, I would need a general lemma:
lexicographically ordered, FO-defined token blocks concatenate to the corresponding Lean
list. Nothing like it exists in the library.

### Estimate

* (a) is a few hundred to about a thousand lines of Lean: canonical databases, paths in a
  parallel-path database, the `A*` atoms.
* (b) and (c) together are, by comparison with the library's own tiling and wide-machine
  hardness developments (`Problems/Wide/` is about 100k lines), at least on the order of
  10–20k lines.

That is far beyond what I could carry to a checked state here.

## What I tried

* I read `Problem.lean`, `Spec.lean`, both notes files, and the library's README and
  CONTRIBUTING.
* I read the hardness interface (`EXPSPACE_hard_of_sopfpDefinable`, `cofinalHard_iff`) and
  the definitions of the EXPSPACE-hard sources (`WideCorridor`, `wideTileData`,
  `TileData.IsCorridor`).
* I read the paper's proof chain: Corollary 6.4 → Lemma 6.3 / Theorem 6.2 → Proposition 6.1
  → [8, Lemma 8].
* I searched the library for any reusable EXPSPACE-hard problem closer to regular
  expressions, and for any reduction targeting a token-string or word structure. I found
  none.
* I checked that the project builds up to `Spec` (`lake build Spec` succeeds).

None of the arguments above was checked in Lean. They are sketches.
