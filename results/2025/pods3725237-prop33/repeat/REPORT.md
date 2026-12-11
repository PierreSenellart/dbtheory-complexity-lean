# REPORT: Proposition 3.3 (non-redundancy of (U)CRPQs is EXPSPACE-complete)

**Outcome:** `theorem main : MainStatement` is **not proved**. `scripts/check.sh`
prints `CHECK FAILED: sorry is used`.

**Classification.** The obstacle is **the library lacks something**. Both halves
of the paper's proof rest on results the paper cites rather than proves, and
neither those results nor any of the automata theory they need exist in the
DescriptiveComplexity library or in Mathlib. Formalizing them from scratch, in
the library's logical framework and against the binary word encoding of
`Spec.lean`, is a project far larger than this run. I stopped because of that
scale, not because I found a mistake.

I believe `MainStatement` is **true as formalized**. I found no counterexample
and no mismatch with the paper (see "Soundness checks" below). I also see no
error in the paper's own argument.

## What the paper's proof uses

Proposition 3.3's proof (full version, §3.1) is short because it delegates the
real work:

1. **Upper bound.** "The upper bound is trivial: for every atom we remove it and
   check equivalence." This relies on the classical result that UCRPQ
   containment and equivalence are in EXPSPACE (Calvanese–De Giacomo–Lenzerini–
   Vardi 2000; Florescu–Levy–Suciu 1998). The paper uses this result but does
   not prove it.
2. **Lower bound.** This reduces from Proposition 6.1: containment
   `x' —K→ y' ⫅ ⋀ᵢ x —Lᵢ→ y` of Boolean CRPQs is EXPSPACE-hard, with
   side conditions. Proposition 6.1 is in turn a "variation on [8, Lemma 8]"
   (Figueira's reduction from `2ⁿ`-corridor tiling). Its proof is given by
   inspecting the proof in [8, pp. 15–17]. The paper then adds `#·K·#` and
   `Lᵢ ∪ {@ᵢ}`, and shows that δ is redundant iff the containment holds.

## What a Lean proof would need (none of it exists in the library)

`EXPSPACE` is defined as SO(≤, PFP) definability (`mem_EXPSPACE_iff`).
Hardness means first-order reductions `≤ʳᶠᵒ[≤]` from every SO(PFP)-definable
problem. In practice that is one reduction from `WideCorridor` or
`WideAcceptSpace`, composed with theirs.

* **Membership.** This needs an SO(PFP) definition, or a reduction to
  `WideAcceptSpace`, of "for every atom, `Γ.removeAtom i j ⫅ Γ` fails". That
  takes three things:
  * a Lean proof of the EXPSPACE containment algorithm's correctness, i.e. an
    exponential-size abstraction of the expansions of a CRPQ with respect to a
    UCRPQ, together with its soundness and completeness;
  * a proof that the abstraction can be computed in exponential space, carried
    out over the expansion universe of a PFP;
  * the parsing, inside the logic, of the word structure of `Spec.lean`. Names
    there are binary digit blocks, and even testing two of them for equality is
    not first-order.

  The library has no regular-path-query semantics, no NFA theory and no
  CRPQ containment results. The `HeadAutomaton` and `Machine` modules are
  unrelated.
* **Hardness.** This needs a first-order interpretation, over ordered input
  structures, from `WideCorridor` (or a wide machine) to well-formed word
  structures that spell `ser Γ` for a single-disjunct `Γ`. The output must
  contain:
  * Figueira's NFAs for encoding errors and for horizontal and vertical tiling
    errors, the latter comparing `n`-bit counters bit by bit;
  * every state, letter and variable written in canonical binary with role tags,
    exactly as `Spec.ser` lays it out.

  On top of the interpretation, it needs a proof that the containment holds iff
  the corridor is *not* tileable. Since EXPSPACE is closed under complement
  (`EXPSPACE_eq_coEXPSPACE`), the polarity can be fixed, but only at the cost of
  yet another composition.

For scale: the library's two existing EXPSPACE-complete problems (`WideCorridor`
and `WideAcceptSpace`) took about 99,000 lines in `Problems/Wide/`, with the
problem semantics already in place. The present result needs a comparable
hardness development, plus a membership proof for an automata-theoretic
algorithm that has no counterpart in the library.

## What was done

* `Proof/Basic.lean` is checked by Lean, with no `sorry` and no axioms beyond
  the standard ones. It contains the reduction of redundancy to containment
  that the upper bound uses:
  * `Problem.UCRPQ.contained_removeAtom`: `Γ ⫅ Γ.removeAtom i j` always holds,
    since removing an atom only weakens a disjunct. The same mapping still works,
    and the remaining variables are a subset of the old ones.
  * `Problem.UCRPQ.redundant_iff`: `Γ` is redundant iff some
    `Γ.removeAtom i j ⫅ Γ`.
* `Proof.lean` imports `Proof.Basic`. `main` is still `sorry`.

## Soundness checks of the formalization (sketches, not checked in Lean)

I looked for ways `MainStatement` could be false as formalized and found none:

* **Letters are in ℕ, and databases may use any letter.** An edge whose label
  occurs in no NFA cannot lie on a witnessing path, so containment is unaffected.
  The fresh letters `@ᵢ` and `#` that the reduction needs are available.
* **Finite databases only.** Expansions are finite, so containment is the
  classical notion.
* **Removing an atom can drop variables from `vars`.** This matches the paper,
  and the monotonicity lemma above holds regardless.
* **Empty languages and ε.** Proposition 6.1's instances have no empty
  languages and no ε. The modified languages `#K#` and `Lᵢ ∪ {@ᵢ}` keep that.
* **I re-checked the paper's lower-bound argument against these semantics.**
  * Take the expansion of δ′ (δ without `x —Lⱼ→ y`) that uses `@ᵢ` for each
    `i ≠ j`.
  * The `K` atom must land on the `#…#` path, because no other path contains `#`.
  * If `x` and `y` also land on that path, then a single factor of the `K`-word
    lies in every `Lᵢ`. That is containment for this `K`-word.
  * Otherwise `x —Lⱼ→ y` would have to map to some `@ᵢ` edge, or to an empty
    path. That is impossible, because `@ᵢ ∉ Lⱼ` and `ε ∉ Lⱼ`.
  * The other directions are immediate.
  * One small point: the extracted text of the proof says "δ is non-redundant
    iff containment". The intended statement, consistent with items (a)–(d)
    that follow it, is "δ is redundant iff containment". That is a typo or an
    extraction artefact, not a gap.
* **The CRPQ/UCRPQ restrictions sit in `IsYes`** (`length = 1`, equal arities).
  The reduction output has one disjunct, so the hardness for CRPQs carries over
  to UCRPQs, and membership is unaffected.
* **A first-order reduction has to write names in binary.** This is possible
  without BIT, by using names whose binary form is laid out by the order alone,
  e.g. `2^k`, which is a `1` followed by `k` zeros. The total size stays
  polynomial.

## Where progress stopped

After the groundwork lemma. The next steps would each be a large development:

1. RPQ/CRPQ expansions and the "containment iff every expansion matches"
   characterization.
2. The EXPSPACE abstraction and its SO(PFP) definition over the binary word
   encoding.
3. Figueira's tiling reduction as a first-order interpretation into `Spec.ser`
   words, with its correctness proof.
4. The δ construction of Proposition 3.3.

I did not attempt these within this run.
