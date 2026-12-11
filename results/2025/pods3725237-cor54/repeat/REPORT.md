# Report: `theorem main : MainStatement` (Corollary 5.4) not proved

**Verdict: genuinely stuck because of scale.** I found no reason to think `MainStatement` is
false: as far as I can tell it is a faithful statement of a true result. But a proof would
need two large formalizations that neither the paper nor the library provides. Both would be
far bigger than anything I could finish and check here. `Proof.lean` is unchanged (it still
contains `sorry`), so `scripts/check.sh` does not pass.

On the four categories in the task:

* **`MainStatement` false as formalized?** I don't think so. See §3.
* **Paper's result false?** No evidence of that.
* **Gap in the paper's proof?** The paper's own argument is sound once one small step is
  repaired (§2.1). It does rest on results it only cites, for both membership and hardness.
  For a formal proof those results would have to be rebuilt from scratch (§2).
* **Library lacks something?** It lacks the whole subject area: nothing on automata, regular
  languages, RPQs/CRPQs or their containment, and no EXPSPACE-complete problem close to
  query containment. Its generic machinery (the class `EXPSPACE`, ordered relativized FO
  reductions, wide-corridor tiling and wide machines as EXPSPACE-complete problems) is
  enough *in principle*. So this is "missing a large amount of domain theory", not "missing
  a capability".

## 1. What `MainStatement` asks for

`MainStatement := EXPSPACE.Complete (Spec.wellFormed ⊓ Spec.problem)`. Using
`DescriptiveComplexity/Exponential/Classes.lean`, this splits into two parts:

1. **Membership.** `SOPFPDefinable (wellFormed ⊓ problem)` must hold. This means SO(≤, PFP)
   definability, or equivalently `PSPACE.exp` definability (PSPACE read over an exponential
   expansion), over *all* finite `Spec.L`-structures, not only encodings. Another route is an
   ordered FO reduction to a library EXPSPACE problem such as `WideAcceptSpace` or
   `WideCorridor`. That route needs a "wide machine" or tile system, built inside the
   interpretation, that carries out an EXPSPACE algorithm for UCRPQ minimization.
2. **Hardness.** Every SO(PFP)-definable problem must reduce to the problem by `≤ʳᶠᵒ[≤]`.
   In practice this means one relativized ordered FO interpretation
   `WideCorridor ≤ʳᶠᵒ[≤] wellFormed ⊓ problem`, composed with `wideCorridor_EXPSPACE_hard`.

## 2. Why the paper's proof cannot simply be transcribed

### 2.1 Hardness (Theorem 6.2 → Corollary 5.4)

The paper proves Corollary 5.4's lower bound in one sentence: "ExpSpace-hardness will follow
from Theorem 6.2". The chain behind it is:

* **Theorem 6.2** reduces the restricted containment problem of Proposition 6.1 to "is the
  Boolean CRPQ δ equivalent to a CRPQ with ≤ 1 atom".
* **Proposition 6.1** is the EXPSPACE-hardness of `x —K→ y ⊆? ⋀ⱼ x —Lⱼ→ y`, under the two
  side conditions. Its proof in Appendix E.1 is only "by inspecting [8, Proof of Lemma 8,
  pp. 15–17]" (Figueira) plus a modification of the 2ⁿ-tiling instances.
  * Figueira's reduction (from 2ⁿ-corridor tiling, with binary counters spread over the
    languages `G_i`, `F_C`, `F_H`) is **not reproduced in the paper**.
  * So a formal proof would have to reconstruct that reduction from the outside source. It
    would then have to be expressed as a first-order interpretation from the library's
    `Language.wtile` structures. Columns there are *subsets* of the instance, so the n-bit
    counters must be indexed by instance elements, and NFA states and transitions must be
    tuples of the interpretation.
  * Its correctness (tilings ↔ words of K with no factor in ⋂ⱼ Lⱼ) and the two side
    conditions would then have to be proved in Lean. For calibration, the library's own
    reductions in `Problems/Wide/` and `Problems/Tiling/` already run to tens of thousands of
    lines. This one would come on top of a regular-language and NFA theory that the library
    does not have.

**A small step the paper skips (repairable).** Theorem 6.2 is about the target being a single
CRPQ. Corollary 5.4 needs the target to be a *union* of CRPQs with ≤ k atoms each. Here is a
sketch, not checked in Lean, that the argument carries over with Γ = {δ} and k = 1. Let
Δ = {ζ₁,…,ζₘ}, each with ≤ 1 atom, and Δ ≡ δ.

* **No zero-atom or ε-loop disjuncts.** δ is false on the one-node, edgeless database, since
  K ≠ ∅ and ε ∉ K. So Δ has no zero-atom disjunct and no self-loop `x —M→ x` with ε ∈ M.
* **Self-loops don't matter.** The remaining self-loops are false on acyclic databases.
* **Bound on M.** Let M be the union of the languages Mₗ of the disjuncts `x —Mₗ→ y` with
  x ≠ y. From ζₗ ⊆ δ, evaluated on path databases, we get M ⊆ 𝔸*(⋂ⱼLⱼ)𝔸*.
* **Choice of the vᵢ.** For each i, condition (2) of Proposition 6.1 gives vᵢ ∈ Lᵢ with no
  factor in M. Otherwise 𝔸*Lᵢ𝔸* = 𝔸*(⋂ⱼLⱼ)𝔸*.
* **Conclusion.** For u ∈ K, take the "parallel paths u, v₁,…,v_p" database. It satisfies δ,
  hence some ζₗ, through a path inside a single branch. That path can only be a factor of u.
  So K ⊆ 𝔸*M𝔸* ⊆ 𝔸*(⋂ⱼLⱼ)𝔸*, i.e. γ₁ ⊆ γ₂.
* **Converse.** This is Claim E.1 unchanged, with Δ = {γ₁}.

So the reduction is correct for UCRPQ targets too.

### 2.2 Membership (Prop. 5.2, Lemma 5.3, Corollary 5.4)

The upper bound needs the following:

* **Semantics.** The theory of expansions, refinements, homomorphisms and contractions of
  CRPQs, with Fact 3.2 and the "contraction whose underlying graph is a minor" property used
  in Prop. 5.2 (3). None of this exists in the project or the library.
* **Lemma 5.3.** The proof by pumping arguments of `App^{≤m} ≡ App^{≤+∞}` (bounded
  contraction length, then bounded refinement length), with the details in Appendix D.1.
* **Containment algorithm.** An EXPSPACE algorithm for containment of a UCRPQ in a union of
  exponentially many polynomial-size CRPQs. The paper cites this as "[12, Proposition 3.11]
  (see also proof of Theorem 4.1)", building on the classical EXPSPACE upper bound for CRPQ
  containment [3, 16]. It is **not proved in the paper**.
* **Expressing it in the library's logic.** The algorithm would have to be written in
  SO(≤, PFP), or as PSPACE over an exponential expansion, or as a wide machine. It would have
  to work over arbitrary well-formed `Spec.L`-structures, through `Spec.Rep`.

Each item is a substantial formalization project on its own. Taken together, I judged that
they could not be completed in this session.

## 3. Why I believe `MainStatement` is true as formalized

I looked for mismatches between `Problem.lean`/`Spec.lean` and the paper that could make the
formal statement false, and found none that matter:

* **Finite databases.** CRPQ containment and equivalence over finite databases agree with
  the unrestricted notion, because counterexamples can be taken to be canonical databases,
  which are finite.
* **Edge labels and Δ restricted to 𝔸.** This matches the paper's problem. Ill-formed inputs
  are no-instances, which does not change the complexity.
* **Encoding size.** A well-formed `Spec.L`-structure represents its decoded instance
  (`Spec.rep_dec`). That instance has size polynomial in the structure: names become indices,
  `numStates = |S|`, and the arity and k are in unary. So the upper bound transfers to
  arbitrary structures, not only to encodings. Padding keeps the encoding linear in
  `Problem.size`. So the size measures don't hide an exponential.
* **Hardness target.** A tiling-based reduction would produce structures that encode real
  Boolean instances (arity 0, k = 1). These are well formed, and on them `Spec.problem`
  agrees with `IsYes` (`Spec.problem_iff_of_rep`).

## 4. What was done

* Read the problem and spec files and their notes, the relevant parts of the paper (§5.2,
  Appendix D.1, §6.1, Appendix E.1), and the library's definitions of `EXPSPACE`,
  `EXPSPACE.Hard`/`Complete` and its EXPSPACE-complete problems (`WideCorridor`,
  `WideAcceptSpace`).
* Checked that the library has no material on automata, regular languages or RPQs (a search
  for `NFA`, `CRPQ` and `regular path` finds only the unrelated head automata).
* Wrote the repair sketch for the UCRPQ-target hardness argument (§2.1). It was not checked
  in Lean.
* No Lean code was written. `Proof.lean` is untouched and still contains `sorry`.
