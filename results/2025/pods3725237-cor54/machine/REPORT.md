# Report: `MainStatement` (Corollary 5.4, UCRPQ minimization is ExpSpace-complete) was not proved

**Category: genuinely stuck. The proof is far too large to build, and the library lacks the
infrastructure it needs.** I found no sign that `MainStatement` is false as formalized, and no
sign that the paper's result is false. I did not find an unrepairable error in the paper's
proof. One step of the hardness argument is too brief, and I give a repair sketch below. What
blocks the proof is size: the library lacks all of the needed theory, so the whole of it would
have to be built from scratch. `Proof.lean` is unchanged and still contains its `sorry`, so
`scripts/check.sh` does not pass.

## What `MainStatement` requires

`MainStatement` is `PolyTimeComplete @EXPSPACE Spec.enc {i | IsYes i}`. That is two separate
results, both about the library's concrete multi-tape Turing machines.

1. **Membership:** a binary multi-tape TM that decides `IsYes` on `Spec.enc`-encoded instances
   within `c₁·2^(n^k)+c₂` visited work-tape cells (`DSPACE`, `Classes/Space/Basic.lean`).
2. **Hardness:** for every `α : Type`, every encoding `enc : α ↪ List Bool` and every
   `A ∈ EXPSPACE enc`, a map `f : α → Instance` that a TM computes in polynomial time
   (`ComputableInPolyTime`), with `a ∈ A ↔ IsYes (f a)`.

## What the library provides and what it lacks

I searched the whole of `CslibFrontier` (the `Reduction.lean` index, `Problems/`,
`Classes/Space*`, `Classes/EXPSPACE*`):

* **No EXPSPACE-hard or EXPSPACE-complete problem exists.** `EXPSPACE` appears only in its
  definition, the inclusions `PSPACE ⊆ EXPSPACE` and `EXP ⊆ EXPSPACE`, and the separation
  `PSPACE ⊊ EXPSPACE`. The closest results are the EXP-completeness of `BoundedHalting` and
  `BoundedTermination` (time-bounded, with a binary bound) and the PSPACE-completeness of TQBF.
  So hardness cannot be a chain of reductions from a known problem. It must be a **generic
  reduction from an arbitrary exponential-space machine** of the library's TM model.
* **There is nothing on regular path queries, CRPQ containment, the 2ⁿ-tiling problem, or
  automata-based space-bounded decision procedures.**

## The work that would be needed

**Hardness** (the paper: Theorem 6.2, which builds on Proposition 6.1, a variant of Figueira's
Lemma 8, which builds on the 2ⁿ-tiling problem):
* Show that 2ⁿ-tiling, or acceptance by a `2^(n^k)`-space machine, is EXPSPACE-hard in the
  library's model. This is a generic reduction for exponential space: encode the
  exponentially long configurations of an arbitrary binary multi-tape TM with visited-cell
  space semantics. The library has nothing like it.
* Formalize Figueira's reduction to Boolean CRPQ containment `x –K→ y ⊆ ⋀ x –Lᵢ→ y`. It needs
  polynomial-size NFAs that detect every kind of encoding, counter, horizontal and vertical
  error, with proofs that they are correct, plus conditions (1) and (2) of Proposition 6.1.
  Those conditions need the padded tiling instances from the proof of Proposition 6.1.
* Formalize the reduction of Theorem 6.2 and its correctness (Claims E.1 and E.2), using
  expansions and canonical databases.
* Build a TM that computes the composed reduction in polynomial time, outputting `Spec.enc`.

**Membership** (the paper: Proposition 5.2, Lemma 5.3, and [12, Prop. 3.11]):
* Formalize expansions, refinements, homomorphisms, contractions and minors of CRPQs. Then
  prove Proposition 5.2: `App∞_C(Γ)` is the maximal under-approximation. Then prove Lemma 5.3:
  the bounds on contraction length and refinement length, by a pumping argument on NFA states.
  Together these show that `IsYes` reduces to `Γ ⊆ App^{≤m}_C(Γ)` for an exponentially large
  UCRPQ with polynomial-size disjuncts.
* Formalize an ExpSpace upper bound for containment of a UCRPQ in such a union. This means
  either the automata-theoretic algorithm of [12], or a proof that counterexamples have
  exponential size followed by brute force. Neither is in the library.
* Build a TM that runs it in `2^poly` visited cells, with a proof. The library's automation
  (`fun_prop` and `polytime`) targets polynomial time. It has no comparable support for
  exponential-space algorithms.

Each of these is a large formalization project on its own (the library's TQBF development is
about 2,400 lines and covers a far simpler problem). Together they are far beyond what I can
build and check here. I did not start a partial development: no piece would be usable unless
the whole proof were completed.

## Checks for a statement that is false as formalized (none found)

I read `Problem.lean`, `Spec.lean` and both notes files closely, looking for a mismatch that
would make `MainStatement` false. I found none. All of the following are sketches; none was
checked in Lean.

* The yes-instances are not trivial. For `k = 0` and `Γ = (x –a→ y)` with outputs `(x, y)`,
  there is no equivalent query. So the problem is not in P for a degenerate reason.
* A binary `k` is harmless. If `k` is at least the largest number of atoms in a disjunct of `Γ`,
  the answer is "well-formed", and that is easy to check.
* Boolean queries (arity 0), finite databases, the empty database, variables on a subtype and
  NFAs without ε-transitions all match the paper's semantics. The Theorem 6.2 instance uses a
  fixed alphabet, and the formalization can supply it as part of the instance.
* **Unions versus a single CRPQ.** Corollary 5.4 says hardness "follows from Theorem 6.2".
  But Theorem 6.2 asks whether the query is equivalent to *a single* CRPQ with one atom. For
  UCRPQs the question is equivalence to a *union* of one-atom CRPQs, and the paper's own
  Section 5 example shows that unions can be strictly more expressive. I checked, as a sketch,
  that Claim E.2 still holds for unions. Suppose `δ ≡ ⋁ ζᵢ`, where each `ζᵢ` has at most one
  atom.
  * A zero-atom `ζᵢ` holds on the empty database, and `δ` does not.
  * A self-loop `ζᵢ` either has `ε ∈ M` and holds on a single-node database, which `δ` does
    not, or it fails on the acyclic canonical databases of `δ`.
  * So each `ζᵢ` is `x –Mᵢ→ y` with `Mᵢ ⊆ 𝔸*(⋂ⱼLⱼ)𝔸*`.
  * Condition (2) of Proposition 6.1 gives, for each `j`, a word `vⱼ ∈ Lⱼ` with no factor in
    `𝔸*(⋂Lⱼ)𝔸*`, so no factor in any `Mᵢ`.
  * The canonical database built from `u ∈ K` and the words `vⱼ` must then give `u` a factor
    in some `Mᵢ`. Hence `K ⊆ 𝔸*(⋂Lⱼ)𝔸*`, which is `γ₁ ⊆ γ₂`.

  So the hardness transfer is correct, although the paper does not spell it out.

## Summary

* `MainStatement` is, as far as I can tell, true, and the paper's argument is sound once the
  union case of Claim E.2 is filled in as above.
* It was not proved. The library has no EXPSPACE-hard problem and no theory of regular path
  queries or their containment. Both the generic EXPSPACE-hardness reduction and the
  exponential-space containment algorithm would have to be formalized from scratch, together
  with their Turing-machine implementations, and that is beyond the scope of this run.
