# Report: `theorem main : MainStatement` was not proved

**Status.** `Proof.lean` still has `sorry`. `scripts/check.sh` does not print `CHECK PASSED`.

**What blocks the proof:** *the paper's proof has a gap that I could not repair.* The gap is in
the Π^p_2-hardness half of Theorem 5.5. The paper gets hardness from Corollary 6.4(3), which
combines Lemma 6.3 with Lemma E.17. Lemma E.17 is false as stated for CRPQs over simple regular
expressions that use alternation `a₁ + ⋯ + aₘ` with `m ≥ 2`. Its proof is wrong in the same place,
and the reduction it supplies gives wrong answers. A concrete counterexample is below; its two key
facts are **checked in Lean**.

The gap concerns the paper's proof. I do not claim that `MainStatement` or Theorem 5.5 is false.
I believe the theorem is probably true. A different hardness reduction, or a different source
problem for the same reduction, may well work. But neither the paper nor anything I could check
supplies one.

Separately from the gap, the membership half is also far from formalized (see the last section).

## 1. The gap in the hardness proof (Lemma 6.3 + Lemma E.17)

The paper's proof of Theorem 5.5 ends with "Π^p_2-hardness follows from Corollary 6.4". Its item
(3) is proved (full version, end of Appendix E) "from Lemmas 6.3, E.14 and E.17", together with
the Π^p_2-hardness of containment for CRPQ(SRE) from [9, Theorem 4.2].

* **Lemma 6.3 (UCRPQ case).** Given a containment instance `γ₁ ⊆? γ₂`, apply a strong
  canonization `⟨γ₁,γ₂⟩ ↦ ⟨δ₁,δ₂⟩`. Output the minimization instance `⟨δ₁ ∧ δ₂, ‖δ₁‖_at⟩`,
  where `∧` is disjoint conjunction. The proof (Claim E.13) relies on axiom (SCnz)_str-onto.
* **Lemma E.17** claims that strong canonization is computable in polynomial time for CRPQ(SRE).
  The construction has three steps:
  1. Repeatedly remove locally redundant atoms of `γ₁`.
  2. "Refine in γ₁′ each atom so that each atom is either labelled by `a` or `a⁺`".
  3. Set `δ₂ := γ₂` and `δ₁ := γ₁′ ∧ ⋀ₓ x —▽ₓ→ x`, where each `▽ₓ` is a fresh letter.

**Where the proof breaks.** Step 2 is impossible for a factor `a₁ + ⋯ + aₘ` with `m ≥ 2`. Such a
factor cannot be refined into `a` / `a⁺` atoms. The proof of (SCnz)_str-onto then argues only the
cases `L = {▽ₓ}`, `L = {a}` and `L = a⁺`. The `{a}` case uses the fact that a non-locally-redundant
`a`-atom is the only `a`-edge between its endpoints. That fails for alternations, because two
atoms `x —(a+b)→ y` and `x —(a+c)→ y` can both be expanded into the same `a`-edge.

**Counterexample.** Alphabet `{a, b, c}`. Take

* `γ₁() = x —(a+b)→ y ∧ x —(a+c)→ y`;
* `γ₂() = u —b→ v`.

1. **`γ₁ ⊈ γ₂`.** The database with the single edge `0 —a→ 1` satisfies `γ₁` (both atoms read
   `a`) but has no `b`-edge.
2. **Running the construction.** Neither atom of `γ₁` is locally redundant: the only other path
   from `x` to `y` is the other atom, and `{a,c} ⊄ {a,b}`, `{a,b} ⊄ {a,c}`. So `γ₁′ = γ₁`. Step 2
   cannot change these one-factor atoms. Hence `δ₁ = γ₁ ∧ x —▽x→ x ∧ y —▽y→ y` and `‖δ₁‖_at = 4`.
   The reduction outputs `⟨δ₁ ∧ γ₂, 4⟩`.
3. **The output is a yes-instance.** `δ₁ ∧ γ₂` is equivalent to the union of three CRPQs with 4
   atoms each:
   * `D₁ = x—▽x→x ∧ y—▽y→y ∧ x—a→y ∧ u—b→v`
   * `D₂ = x—▽x→x ∧ y—▽y→y ∧ x—b→y ∧ x—a→y`
   * `D₃ = x—▽x→x ∧ y—▽y→y ∧ x—b→y ∧ x—c→y`

   The argument is a case analysis on which letters the two alternation atoms read:
   * `(a,a)` and `(a,c)` are covered by `D₁`;
   * `(b,a)` by `D₂`;
   * `(b,c)` by `D₃`;
   * conversely, in `D₂` and `D₃` the edge `x—b→y` witnesses `γ₂`.

So the reduction maps a no-instance of containment to a yes-instance of minimization. The
violated axiom is (SCnz)_str-onto. Take `D₁` = the expansion choosing `(a, c)` and `D₁′` = the one
choosing `(a, a)`. The homomorphism `D₁′ → D₁` (identity on variables) is not strong onto: the
`c`-edge is not covered. Even if the minimized query is restricted to UCRPQ(SRE), this is still a
counterexample: `D₁`, `D₂`, `D₃` are SRE queries.

**Lean check.** `report/Counterexample.lean` is a standalone file, not part of the build. Run it
with `lake env lean report/Counterexample.lean`. Using exactly the definitions of `Problem.lean`
(letters `a,b,c,▽x,▽y = 0,…,4`), it proves:

* `Counterexample.reduced_isYes : Problem.IsYes ⟨{0,…,4}, δ₁ ∧ γ₂, 4⟩`. This includes the
  equivalence with `D₁ ∨ D₂ ∨ D₃` over every finite graph database.
* `Counterexample.not_contained`: a graph database over `{0,…,4}` satisfying `γ₁` but not `γ₂`.

Both use only `propext`, `Classical.choice` and `Quot.sound`. The facts that `γ₁` has no locally
redundant atom and that step 2 leaves it unchanged are paper-level observations, argued above and
not formalized.

**Why I could not repair it.**

* The construction works only when `γ₁`'s SREs have no alternation with `m ≥ 2`, that is when
  they are concatenations of single letters and `a⁺`. Then step 2 makes sense.
* So the paper's route would need Π^p_2-hardness of containment `γ₁ ⊆ γ₂` with `γ₁` restricted in
  that way. The paper cites [9, Theorem 4.2] only for CRPQ(SRE) in general. I have no access to [9]
  to check whether its hard instances satisfy this restriction.
* Splitting alternations into a union does not help. It turns `δ₁` into a UCRPQ, not a CRPQ, which
  Lemma 6.3 does not allow, and the union is exponentially large.
* A new direct reduction from `PiSAT 2` (the Π^p_2-complete problem in the library,
  `Cslib.Complexity.PiSAT_piPComplete`) would be new research. Its correctness argument would
  still go through the paper's Semantical Structure machinery (Proposition 3.6, Corollary B.4),
  which is used in Claim E.13.

## 2. The membership half (Π^p_2 upper bound)

I found no error here, but this half is also far beyond what could be formalized. It needs all of
the following:

* **Lemma 5.3 and Proposition 5.2.** Maximal under-approximations: refinements, contractions,
  "explicit approximations", and two pumping arguments.
* **Claim 5.6.** A small-counterexample property for atoms `a⁺`, `a₁+⋯+aₘ`, `A*`. The paper gives
  only a sketch.
* **[9, Theorem 4.2].** An NP procedure for `ξ ⊆ Δ_App`. This is an external result that is not
  proved in the paper.
* **The cap on `k`.** If `k` is at least the number of atoms of `Γ`, the instance is trivially yes.
  This makes the binary `k` harmless.
* **A polynomial-time verifier in the library's multitape-TM model.** It must work on the bit
  encoding `Spec.enc`, including polynomial-time decoding and well-formedness checking, and be
  turned into `Cslib.Complexity.PiP 2` membership.

The library provides the complexity framework: `PiP`, `PiPComplete`, closure lemmas such as
`mem_PiP_of_forall_length`, and `PiSAT_piPComplete`. It provides nothing about CRPQs, expansions,
homomorphisms or containment, so all of that would have to be built from scratch.

## 3. Summary

| Part | Status |
|---|---|
| `MainStatement` as formalized | I found no discrepancy with the paper's Theorem 5.5 / footnote 12 and believe it faithfully states the result. I do not claim it is false. |
| Hardness (Cor. 6.4(3) via Lemma 6.3 + Lemma E.17) | Lemma E.17 is false for SREs with alternation. Counterexample above, its two key facts checked in Lean (`report/Counterexample.lean`). Not repaired. |
| Membership (Lemma 5.3, Claim 5.6, [9, Thm 4.2]) | No error found. Not formalized: far too large, and it depends on an external result. |
| `Proof.lean` | Unchanged (`sorry`). `scripts/check.sh` does not pass. |
