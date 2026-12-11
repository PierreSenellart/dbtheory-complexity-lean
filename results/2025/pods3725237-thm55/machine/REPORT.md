# REPORT: `theorem main : MainStatement` was not proved

**Outcome.** I stopped without a proof. `Proof.lean` is unchanged, still `sorry`, so
`scripts/check.sh` does not print CHECK PASSED. Two things block the proof:

* **The library lacks what is needed.** cslib-frontier has no theory of CRPQs, expansions,
  homomorphisms of graph databases or containment. It also has no Π₂ᵖ-hardness result for any
  query-containment problem.
* **The work involved is far too large.** Neither half of the paper's proof is self-contained.
  One step (Π₂ᵖ-hardness of containment for CRPQ(SRE)) is only cited, from another paper. Others
  are proof sketches. Every algorithm would also have to be certified on multitape Turing
  machines.

**I did not find any reason to think `MainStatement` is false.** Nor did I find any reason to
think the paper's result is false. Of the four categories in the task, this is closest to
"the library lacks something", together with "genuinely stuck". It is **not** a claim that the
statement or the paper is wrong.

## What I checked

1. **Faithfulness of the statement.** I read `Problem.lean`, `Spec.lean`, both NOTES files,
   and the library's definitions of `PiPComplete`, `PolyTimeComplete`, `PiP`,
   `IsAlternatingVerifier` and `PolyTimeReducible`. I looked for edge cases where the
   formalization might differ from the paper, and found none that changes the answer:
   * empty alphabet;
   * empty union, and disjuncts with no atoms;
   * the empty database (`N = 0`) and partial variable assignments;
   * repeated output variables;
   * `k` written in binary (wlog `k ≤ ‖Γ‖_at`, since otherwise Γ itself is a witness);
   * letters written in binary;
   * finite databases;
   * Δ given as regular expressions (Kleene).

   The encoding `Spec.enc` is linear in `Problem.size`, so the two size measures agree.
2. **Build.** `lake build Spec` succeeds with the library cache. The project is in a working
   state.
3. **Library resources.**
   * The only Π₂-complete problems available are `Cslib.Complexity.PiSAT 2` (`PiSAT_piPComplete`,
     arbitrary quantifier-free matrix, encoding `encQBF`) and the universal machine language
     `TMSigmaSAT`.
   * Polynomial-time certificates go through `ComputableInPolyTime` on multitape TMs (the
     `polytime`/`fun_prop` automation, folds, iteration).
   * The library's encodings (`Turing.MultiTapeTM.encList`, `encNat`, …) are not the same as
     `Spec.enc`. Every reduction *into* the problem would therefore also need a TM-certified
     translation into the bit layout of `Spec.encInstance`. The same holds for every verifier
     reading it.

## What a proof needs, and why it is out of reach

### Membership in Π₂ᵖ (the paper's upper bound, §5.2–5.3)

The paper's algorithm rests on four steps:

* **Proposition 5.2.** `App^∞_C(Γ)` is the maximal under-approximation of Γ by queries whose
  underlying graph has at most `k` edges. This needs the full machinery of expansions,
  refinements, contractions and minors, and Fact 3.2.
* **Lemma 5.3.** `App^∞_C(Γ)` is equivalent to a *finite* UCRPQ `Δ_App`, and membership
  `δ ∈ Δ_App` is in NP. This is a two-step pumping argument over "explicit approximations",
  with details in Appendix D.1.
* **Claim 5.6.** A small-counterexample property for UCRPQs whose atoms are `a⁺`, `a₁+⋯+aₘ` or
  `A*`.
* **The NP test for `ξ ⫅ Δ_App`**, from [9, Thm 4.2] and footnote 13.

Only with all four does `IsYes I` turn into a ∀∃ statement over polynomial-size certificates.
That statement then needs a polynomial-time verifier `V : Instance × List Bool → Bool`,
certified as `ComputableInPolyTime V (encPair Spec.enc encBits) encBool`. The verifier must
check refinements, homomorphisms, contraction witnesses and expansions.

The correctness proof needs a quantity of new formal theory (CRPQ semantics through expansions,
Proposition 2.1, minors, contractions, the two pumping lemmas) that I estimate at well over ten
thousand lines.

While reading the proof, I found places that would need repair before formalizing (sketches,
checked by hand only, not in Lean):

* **Forms of the languages in `Δ_App`.** The text says that every expression of `Δ_App` is a
  concatenation of `a⁺`, `a₁+⋯+aₘ` and `A*`. Refinements, as defined in §2, use the
  sublanguages `A_L[q,q']` of an NFA for `L`. For `a⁺`, the looping state gives `A_L[q₁,q₁] = a*`,
  which contains ε. So `Δ_App` can contain `a*`-type factors, which are not of these forms.
  This is repairable: split each `a*` into `ε ∪ a⁺` (a union, which is allowed for `Δ_App`) and
  collapse the variables in the ε case. But the proof as written does not do it.
* **Claim 5.6.** The proof is a short sketch ("replace the a-atom with two a-atoms … and do
  similarly in the atom expansions of ξ″ in the h-preimage"). It has to be redone carefully,
  including preimages inside `A*` atoms that are expanded by ε.

### Π₂ᵖ-hardness (the paper's lower bound, Corollary 6.4(3))

The paper derives hardness from three results:

* **Lemma 6.3.** Containment reduces to minimization, given a strong-canonization oracle.
* **Lemma E.17.** Strong canonization is polynomial-time for CRPQ(SRE).
* **Π₂ᵖ-hardness of containment for Boolean CRPQ(SRE).** This is *not proved in the paper*. It
  is cited from [9]: Figueira, Godbole, Krishna, Martens, Niewerth, Trautner, *Containment of
  Simple Conjunctive Regular Path Queries*, KR 2020.

A formal proof would therefore need:

* a polynomial-time reduction from `PiSAT 2` to containment of CRPQ(SRE), with its correctness
  proof. This means reconstructing or designing a reduction that the paper does not contain.
* the correctness of Lemma 6.3 against *every* UCRPQ Δ with arbitrary regular languages and at
  most `k` atoms per disjunct (Claim E.13). That proof depends on Proposition 3.6, Corollary
  B.4 (counting segments of expansions under homomorphisms) and the "strong onto" analysis of
  Lemma E.17.
* TM certificates that the composed reduction `QBF → Problem.Instance` is polynomial-time
  computable into the custom bit encoding `Spec.enc`.

The UCRPQ case of Claim E.13 is only sketched ("the same proof as in the case of CRPQs
apply"). As written, its last step needs care: the claim that "because of M" the homomorphism
`Z⁺ → D₁ ⊕ G₂` lands in `D₁` is not justified, because an expansion of ζ⁺ may use words without
M-letters. I believe it can be repaired for the canonization of Lemma E.17. Every variable
there carries its own fresh loop `▽x`, so the segment count `‖δ₁‖_at` forces all edges of `Z`
into the copy of `D₁′`, and then `D₂′ → D₁` follows. This is a sketch only; I did not check it
in Lean.

## Where progress stopped

I stopped after the analysis above, before writing any Lean beyond confirming that the project
builds. Both halves need large new developments with nothing in the library to build on:

* the CRPQ theory and approximation lemmas for membership;
* an external Π₂ᵖ-hardness proof plus the canonization argument for hardness;
* Turing-machine certificates for a verifier and a reduction over a custom encoding.

Delivering this as a complete, `sorry`-free proof was not realistic in this session. A partial
development would not have met the acceptance check. I therefore leave `Proof.lean` as it was
and record the situation here.
