# REPORT: `MainStatement` (Corollary 5.4, UCRPQ minimization is ExpSpace-complete)

## Verdict

**Genuinely stuck, because of the size of the proof.** I found no reason to think the statement
is false. I believe `MainStatement` is true as formalized and that the paper's result holds.
I did not find an error in the paper's proof that blocks it; one citation is imprecise but
easy to repair (see "Remark on the paper" below). The library does not lack anything
foundational: it has the class `EXPSPACE` and two complete problems for it. What is missing is
the whole theory of CRPQs, and that is not a library gap. A faithful Lean proof would have to
formalize all of the following:

* the paper's Sections 3, 5 and 6;
* the ExpSpace upper bound for UCRPQ containment that the paper cites ([12, Prop. 3.11]);
* Figueira's ExpSpace-hardness construction ([8, Lemma 8]).

All of it has to be phrased in the library's terms: an SO(PFP) definition for membership, and
a first-order interpretation for hardness. I estimate this at tens of thousands of lines of
Lean. For scale, the library's two wide EXPSPACE-complete problems alone (wide machines and
the wide corridor, with the tiling files they import) take about 105,000 lines. This could not
be done in this session, and a partial development would not make `scripts/check.sh` pass.

`Proof.lean` is untouched: it still contains `sorry`, so the check fails.

## What I checked about the formalization (looking for a counterexample)

`MainStatement := EXPSPACE.Complete (Spec.wellFormed ⊓ Spec.problem)` has two parts:

* **membership**: `SOPFPDefinable`;
* **hardness**: cofinal hardness under FO reductions, i.e. every EXPSPACE problem FO-reduces
  to this one.

Hardness could only be refuted by showing the problem is "too easy", which would need a class
separation. Membership could only be refuted by a spec bug that makes the problem harder than
intended. I looked for such bugs and found none:

* **Semantics** (`Problem.lean`): satisfaction, `Equivalent` and well-formedness follow the
  paper. Graph databases are finite and labelled over 𝔸. The empty database is allowed; that
  changes some answers, but not the complexity. For example, ∃x. x —a*→ x needs `k = 1`
  rather than `k = 0`.
* **Encoding size**:
  * `k` is capped at the total number of atoms and the arity at the total output length + 1,
    both written in unary. Capping preserves the answer (`isYes_capInst`).
  * NFA state counts are replaced by the set of mentioned states.
  * Names are single elements.
  * So the universe is linear in the size, and the paper's bounds (exponential in ‖Γ‖) apply.
* **Lemma 5.3's hypotheses**: the class C of graphs with at most `k` edges is closed under
  minors. Up to isomorphism it is finite, since vertices ≤ arity + 2k: CRPQ variables are the
  outputs and the atom endpoints. So Lemma 5.3 applies.
* **Structures**: `problem` is defined through `Rep` on arbitrary well-formed structures.
  `Spec.lean` proves that `Rep` determines the answer (`isYes_of_rep`) and that every nonempty
  well-formed structure represents a decodable instance (`rep_dec`). So no "junk" structure
  changes the complexity.

## What a proof would need

### Membership (`SOPFPDefinable (wellFormed ⊓ problem)`)

The paper's route (Prop. 5.2, Lemma 5.3, Cor. 5.4) is to test whether `Γ ⫅ App^{≤m}_C(Γ)`.
The reverse containment always holds. In Lean this needs:

1. **Expansions and the containment characterization.** Expansions, refinements,
   homomorphisms and contractions of CRPQs. The theorem that `Γ ⫅ Δ` iff every expansion of
   `Γ` is matched by a homomorphism from an expansion of `Δ` (paper §2–3). Fact 3.2
   (contractions preserve equivalence).
2. **The approximation results.**
   * Prop. 5.2: `App∞_C(Γ)` is the maximal under-approximation.
   * Lemma 5.3: the two pumping/contraction steps that bound the length of refinements by
     `m = O(‖Γ‖_at · r_Γ · k)`, and the replacement of the unconstrained atoms by `𝔸*`.
3. **The containment test.** An ExpSpace procedure for `Γ ⫅ Δ` where Δ has exponentially many
   disjuncts of polynomial size ([12, Prop. 3.11]). It would be written as an SO(PFP) formula,
   e.g. through `EXPSPACE_eq_PSPACE_exp` as a PSPACE / FO(PFP) procedure over an exponential
   expansion. An alternative is an FO reduction to `WideAcceptSpace`, which would mean
   programming a wide Turing machine and proving it correct.

The library has no automata, regular-language or CRPQ theory to build on.

### Hardness (`EXPSPACE.Hard (wellFormed ⊓ problem)`)

Starting from `wideCorridor_EXPSPACE_hard` (or `wideAcceptSpace_EXPSPACE_hard`):

1. **Figueira's construction.** An FO interpretation from `Language.wtile` structures to
   `Spec.L` structures that builds the instance of Prop. 6.1 / [8, Lemma 8]:
   * NFAs over a fixed alphabet that encode the 2ⁿ-wide corridor with binary counters, whose
     n bits are the elements of the input structure;
   * the extra "locally valid tile" trick that gives condition (2) of Prop. 6.1.

   Its correctness proof is the ExpSpace-hardness proof of CRPQ containment.
2. **The minimization gadget.** The construction of Theorem 6.2 (the 4-variable query δ), and
   the proof that δ is equivalent to a UCRPQ with ≤ 1 atom per disjunct iff `γ₁ ⫅ γ₂`.

## Remark on the paper (not blocking)

The proof of Cor. 5.4 says hardness "will follow from Theorem 6.2". But Theorem 6.2 is stated
for *CRPQ* minimization, where the target is a single CRPQ. For UCRPQ minimization the target
may be a union of single-atom CRPQs. The paper's own route for unions goes through Lemma 6.3
and Corollary 6.4: strong canonization, plus "Minimization in the class of UCRPQs" in
Appendix E.

The proof of Claim E.2 also adapts directly to unions. This is my own sketch; I did not check
it in Lean:

* Let ζ = ⋁ᵢ ζᵢ ≡ δ, where each ζᵢ has at most one atom.
* No ζᵢ has zero atoms: that disjunct would be true on the empty database, where δ is false.
* No ζᵢ is a self-loop whose language contains ε: it would be true on every nonempty database.
* The other self-loop disjuncts are never satisfied on the canonical databases of δ, which
  are acyclic. So they can be ignored.
* Each remaining disjunct is `x —Mᵢ→ y`, and ζᵢ ⫅ δ gives `Mᵢ ⊆ 𝔸*(⋂ⱼ Lⱼ)𝔸*`.
* Let M = ⋃ᵢ Mᵢ. Suppose every word of some `Lⱼ` had a factor in M. Then
  `𝔸* Lⱼ 𝔸* = 𝔸*(⋂ Lⱼ)𝔸*`, which contradicts condition (2) of Prop. 6.1.
* So we can pick, for each j, a word `vⱼ ∈ Lⱼ` with no factor in M.
* The argument of Claim E.2 then goes through with M in place of the single language of the
  original claim.

So the hardness for UCRPQs holds, with the same fixed `k = 1`.
