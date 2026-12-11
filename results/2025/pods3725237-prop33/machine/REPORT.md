# Report: Proposition 3.3 (non-redundancy of (U)CRPQs is ExpSpace-complete)

**Outcome: `main` is not proved. `scripts/check.sh` prints `CHECK FAILED: sorry is used`.**

**What blocks the proof: the library lacks something.** I found no evidence that `MainStatement`
is false. I also found no evidence that the paper's result is false, or that the paper's own
argument is wrong. The paper's proof of Proposition 3.3 is short because it depends on two
results that it only cites. Neither result is in cslib-frontier, Mathlib or CSLib. Each one would
be a large formalization project in its own right on the library's Turing-machine model, far
beyond what I could build here. I stopped after checking in Lean all of the argument that is the
paper's own (see "What was checked in Lean" below).

## What the proof needs and what is missing

`MainStatement` asks, for `q = crpq` and for `q = ucrpq`, for two things:

1. **Membership**: `{Γ | IsYes q Γ} ∈ EXPSPACE Spec.enc`.
2. **Hardness**: every `A ∈ EXPSPACE enc`, for every type `α` and every encoding `enc`, has a
   polynomial-time reduction to `{Γ | IsYes q Γ}`.

### 1. Membership: an ExpSpace algorithm for (U)CRPQ containment is missing

The paper says: "The upper bound is trivial: for every atom we remove it and check equivalence."
The logical part of this is now checked (`Proof.nonRedundant_iff`, together with
`Proof.contained_removeAtom`). Removing an atom always gives a weaker query. So `Γ` is
non-redundant iff, for each atom, the query with that atom removed is **not contained** in `Γ`.

What remains is the actual upper bound: containment of a CRPQ in a UCRPQ is decidable in
exponential space. The paper does not prove this. It cites the known ExpSpace upper bound
(Calvanese, De Giacomo, Lenzerini, Vardi 2000; Florescu, Levy, Suciu 1998). The library has
general Savitch (`Cslib.Complexity.NSPACE_subset_DSPACE_sq`), so a nondeterministic algorithm would
be enough. Still, to formalize it one would need all of the following:

* the mathematical decision procedure and its correctness proof. Examples are a two-way automaton
  construction, or guessing an expansion word by word while tracking an exponential-size
  "type" (the set of monoid-profile tuples of its factorizations) of each atom word. The
  correctness proof is a nontrivial automata-theoretic argument, and nothing in the libraries
  covers CRPQs, expansions or this argument;
* an implementation as a native `MultiTapeTM` / NTM on `Spec.enc`-encoded inputs, with certified
  space bound `2^{poly(n)}`, built with the library's space-certificate combinators.

### 2. Hardness: there is no ExpSpace-hard problem in the library

The paper's lower bound reduces from Proposition 6.1, Figueira's Lemma 8 [8]: containment
`x —K→ y ⫅? ⋀ⱼ x —Lⱼ→ y` is ExpSpace-hard. In turn, [8] reduces from the 2ⁿ-tiling problem.
The paper proves none of this, beyond a sketch of how to adapt [8]. The library contains **no**
problem that is proved `PolyTimeHard @EXPSPACE`. It also has no generic encoding of the runs of an
exponential-space machine. (The existing hardness results stop at PSPACE (TQBF, via Savitch's
formula and the Cook–Levin tableau) and EXP (bounded halting).) To prove `PolyTimeHard`, one
would therefore need all of the following:

* a generic reduction from an arbitrary native `MultiTapeTM` that decides `A` with
  `c₁·2^{n^k}+c₂` visited cells. Its runs would be encoded as words: rows of exponential length,
  with `n^k`-bit cell addresses. The reduction needs polynomial-size NFAs `K`, `Lⱼ` such that a
  word of `K` has no factor in `⋂ⱼ Lⱼ` iff it encodes an accepting run. This is the
  "intersection compares counters" trick of [8]/[3]. With multi-tape machines, the
  configuration must also be made locally checkable;
* a proof that `γ₁ ⫅ γ₂` over all finite graph databases matches this word condition;
* a `ComputableInPolyTime` certificate for the map `a ↦ reduce K(enc a) Ls(enc a)`, into
  `Spec.enc`.

This is the missing library content: an ExpSpace-hard problem (or a generic ExpSpace tableau),
and an ExpSpace decision procedure for CRPQ containment.

## What was checked in Lean (no `sorry`, standard axioms only)

The files `Proof/Redundancy.lean` and `Proof/Modifications.lean` (about 780 lines) are imported by
`Proof.lean` and built by `lake build`. They check everything in the paper's proof of
Proposition 3.3 that does not depend on the two cited results:

* `Proof.contained_removeAtom`: `Γ ⫅ Γ.removeAtom i j`, so redundancy of an atom is just
  `Γ.removeAtom i j ⫅ Γ`.
* `Proof.nonRedundant_iff`: non-redundancy is the conjunction, over all atoms, of
  non-containments. This is the logical content of the upper bound.
* `Proof.nonRedundant_delta_iff` and `Proof.isYes_delta_iff`: the paper's gadget. Here
  `δ = x' —K→ y' ∧ ⋀ᵢ x —Lᵢ→ y`. Assume each `Lᵢ` accepts a one-letter word `cᵢ` that no other
  `Lⱼ` accepts, no `Lᵢ` accepts `ε`, every word of `K` has length at least 2, and the list of
  `Lᵢ` is nonempty. Then `δ` is non-redundant iff `γ₁ ⊄ γ₂`.
* `Problem.NFA.accepts_wrap` and `Problem.NFA.accepts_addWord1`: NFA constructions for the
  paper's modifications `# · K · #` and `Lᵢ ∪ {@ᵢ}`, with their exact languages.
* `Proof.contained_modified_iff`: the modifications preserve containment when `#` and the `@ᵢ`
  are fresh. The paper only says this is "easy to see".
* `Proof.isYes_reduce_iff`: **the complete reduction of the paper, checked**. Let `K` be any NFA
  and `Ls` any nonempty list of NFAs, none of which accepts `ε`. Then, for both query classes,
  `IsYes q (reduce K Ls) ↔ ¬ [x' —K→ y'] ⫅ [⋀ᵢ x —Lᵢ→ y]`.

What is still missing for hardness, beyond this, is (a) the ExpSpace-hardness of the containment
problem on such instances, and (b) a polynomial-time certificate for `reduce`. Part (b) is
routine but would still be sizable work.

## Remarks on the paper's proof (checked against the Lean development)

* **Typo in the direction of the equivalence.** The paper states "`δ` is non-redundant iff
  `γ₁ ⫅ γ₂`". Its own two bullet points, and the Lean theorem, give the opposite: `δ` is
  **redundant** iff `γ₁ ⫅ γ₂`, i.e. non-redundant iff `γ₁ ⊄ γ₂`. This is harmless for the
  complexity result, because ExpSpace is closed under complement
  (`Cslib.Complexity.compl_mem_EXPSPACE`). It is not an error in the result.
* **Some hypotheses are not needed.** The Lean version needs only that the `Lᵢ` are `ε`-free and
  that there is at least one of them. Freshness of `#` and the `@ᵢ` is arranged by `reduce` itself.
  Condition (2) of Proposition 6.1 (`A*LᵢA* ≠ A*(⋂ⱼLⱼ)A*`) is not used. Neither is the paper's
  property "no word of `K` is a factor of a word of some `Lᵢ`": removing the `K`-atom is refuted
  directly with the one-edge-per-`@ᵢ` database. Nor is `ε ∉ K`, since `#K#` never contains `ε`.
* **No discrepancy found between `MainStatement` and the paper.** The modelling choices are:
  letters in `ℕ`, finite databases, atoms as lists (duplicate atoms are redundant), the empty union
  allowed, and invalid inputs as no-instances. None of them seems to change the truth of the
  statement. With polynomially many letters, containment stays in ExpSpace. The paper's hard
  instances have one disjunct and are well formed, so hardness transfers to both classes.

## Where progress stopped

After the checked results above, every remaining step needs one of the two missing ingredients:
an ExpSpace containment algorithm with its correctness proof and TM implementation, or a generic
ExpSpace-hardness construction on library Turing machines. Each is a large, independent
formalization project well beyond what I could build here, so I stopped.
