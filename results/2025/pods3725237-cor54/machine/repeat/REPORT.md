# REPORT: Corollary 5.4 (UCRPQ minimization is ExpSpace-complete) was not proved

**Outcome.** I stopped. `theorem main : MainStatement` is not proved, and `Proof.lean` is
unchanged: it still has its `sorry`, so `scripts/check.sh` does not pass. I did not write any
partial Lean development.

**Classification.** The main blocker is that **the library lacks something**: it has no
ExpSpace-hard problem and none of the CRPQ or automata theory the proof needs. On top of that,
**I was stuck on scale.** Even with those foundations, the proof the paper sketches would be a
formalization of many thousands of lines, far beyond one session. I found **no evidence that
`MainStatement` is false as formalized**, and no evidence that the paper's result is false. One
step of the paper's proof is only implicit, but I think it can be repaired (see §3).

## 1. What `MainStatement` requires

`MainStatement` is `PolyTimeComplete @EXPSPACE Spec.enc {i | IsYes i}`, which has two parts.

1. **Membership.** You need an explicit multi-tape Turing machine, in the library's model, that
   decides `IsYes` on inputs `Spec.enc I` using space `O(2^(n^k))`. Its space counts the
   visited work-tape cells (`DSPACE`, `DecidableInTimeAndSpace`).
2. **Hardness.** For *every* `α : Type`, every encoding `enc : α ↪ List Bool` and every
   `A ∈ EXPSPACE enc`, you need a reduction `f` with `ComputableInPolyTime f enc Spec.enc`
   and `a ∈ A ↔ f a ∈ IsYes`.

## 2. Why neither part could be built from the library

### Hardness: the library has no ExpSpace-hard problem

I searched `CslibFrontier/`, `CslibFrontierResults/` and `results/`:

- The only results about `EXPSPACE` are its definition, the inclusions `PSPACE ⊆ EXPSPACE` and
  `EXP ⊆ EXPSPACE`, closure under complement, and the separation `PSPACE ⊊ EXPSPACE`.
- No problem is proved `EXPSPACE`-hard. In particular there is no exponential-width (`2^n`)
  tiling problem, no NFA/regex universality with squaring, and no CRPQ containment problem.
- There is no generic reduction from exponential-space machines to anything. The closest
  result is `TQBF_pspaceComplete`. Its hardness proof is specific to polynomial space: it uses
  reachability with recursive quantifiers. Padding does not lift PSPACE-hardness to
  ExpSpace-hardness.

So hardness would have to start from the library's raw `MultiTapeTM` semantics, by way of a
generic reduction. A standard route would be:

1. Build the tableau of a `2^(n^k)`-space machine.
2. Encode it as a `2^n`-tiling, or directly as words with `n`-bit counters described by
   polynomial-size NFAs.
3. Reduce to Boolean CRPQ containment of the restricted shape in Proposition 6.1.
4. Apply the reduction of Theorem 6.2 (Claims E.1 and E.2).
5. Prove every step correct and computable in polynomial time *on Turing machines*, against
   an arbitrary encoding `enc`.

In addition, the paper does not prove Proposition 6.1 itself. It inspects the proof of
Lemma 8 in an external paper (Figueira, ref. [8], pp. 15–17), which is not included in
`paper/`. That reduction would have to be reconstructed from scratch.

### Membership: no CRPQ or automata theory, and an algorithm that needs exponential space

The upper bound decides `Γ ≡ App^{≤m}_C(Γ)`, where C is the class of graphs with at most k
edges. It needs:

- **Proposition 5.2**: maximal under-approximations, through expansions, homomorphisms and
  contractions of CRPQs.
- **Lemma 5.3**: bounding contraction length and refinement length by pumping on NFA states.
  The main text only sketches this; the details are in Appendix D.1.
- **The cap on k**: k is in binary, so it must be capped at the number of atoms of Γ (footnote 1).
- **An ExpSpace containment algorithm for UCRPQs** whose right-hand side is
  exponentially large. The paper cites this from [12, Prop. 3.11] and does not prove it.
- **A Turing-machine implementation** of all of the above, proved to stay within space
  `2^poly`.

ExpSpace is the space version of exponential time, and `EXP ⊆ EXPSPACE` is the only
time-based route into `EXPSPACE` the library offers. That route is unavailable: containment is
ExpSpace-hard, so it is not in `EXP` unless `EXP = EXPSPACE`. The decider therefore has to be
a genuinely space-bounded machine. The library's `space`/`fun_prop` certificates and its
Savitch and nondeterministic-space results are generic machinery. None of them is close to
this algorithm, and neither Mathlib nor CSLib has any CRPQ theory to build on.

## 3. Checks on whether the formal statement is faithful (no counterexample found)

I looked for any mismatch between the paper and `Problem.lean`/`Spec.lean` that could make
`MainStatement` false. I found none. These are sketches, not checked in Lean.

- **Finite databases.** `Equivalent` quantifies only over finite databases. This agrees with
  the paper's equivalence, because containment is witnessed by canonical databases, which are
  finite.
- **Degenerate cases.** Several cases match the paper's semantics: the empty union, CRPQs with
  zero atoms and no variables (true even on the empty database), repeated output variables,
  an empty alphabet, and NFAs without ε-transitions on the Δ side (these still express every
  regular language).
- **Ill-formed inputs.** They are no-instances, and well-formedness is easy to check, so this
  does not affect either direction.
- **Large k.** `k` is in binary, but that is harmless: if `k` is at least the maximum number of
  atoms of a disjunct of Γ, the answer is "yes" exactly when Γ is well formed.
- **Arbitrary encodings in `PolyTimeHard`.** The generic reduction only reads `enc a`, so an
  arbitrary `enc` creates no obstruction.
- **Implicit step in the paper.** Corollary 5.4 says hardness "follows from Theorem 6.2".
  However, Theorem 6.2 is about *CRPQ* minimization with k = 1, not UCRPQ minimization. The
  transfer is not written out, but it can be repaired as follows.
  - Take the δ of Theorem 6.2 and suppose δ ≡ Δ, where Δ is a union of Boolean CRPQs with at
    most one atom each.
  - δ is false on the empty database, so Δ has no disjunct with zero atoms and no variables.
  - Every canonical database of δ is acyclic, and none of δ's languages contains ε. So a
    self-loop disjunct `x —M→ x` is never needed for δ ⊆ Δ.
  - If a self-loop disjunct has ε ∈ M, it is true on every non-empty database. That
    contradicts Δ ⊆ δ, since a single node with no edges does not satisfy δ.
  - Hence δ ≡ ⋁ᵢ (x —Mᵢ→ y) ≡ (x —⋃ᵢMᵢ→ y), a single-atom CRPQ, and Claim E.2 applies.

  Combined with Claim E.1, this gives: γ₁ ⊆ γ₂ if and only if (δ, k = 1) is a yes-instance of
  UCRPQ minimization.

## 4. What I did

1. Read `Problem.lean`, `Spec.lean`, both notes files, `scripts/check.sh` and the relevant
   library modules: `Classes/EXPSPACE.lean`, `Reduction.lean`, `Classes/Space/Basic.lean`,
   `PolyTime.lean`, `Alternation.lean` and `Tactic/Space.lean`.
2. Searched the library, its results inventory and its dependencies for ExpSpace-hard
   problems, tiling, and CRPQ or regular-path-query material. I found none.
3. Read §5.2, Corollary 5.4, §6.1 and Appendices D.1 and E.1 of the full version, and did the
   checks in §3.

I concluded that a complete proof needs the following, none of which exists:

- an ExpSpace-hardness foundation for the library's Turing machines;
- a formal reconstruction of Figueira's Lemma 8;
- a formal theory of CRPQs: expansions, homomorphisms, contractions, Proposition 5.2 and
  Lemma 5.3;
- a space-bounded Turing-machine implementation of UCRPQ containment.

Each item is a major project on its own, so I stopped rather than leave a misleading partial
proof.
