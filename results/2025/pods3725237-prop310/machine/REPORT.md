# Report on Proposition 3.10 (`MainStatement`)

**Outcome: not proved. The blocker is that the library lacks something.** `Proof.lean` is
unchanged (it still contains `sorry`), so `scripts/check.sh` does not pass.

I have no reason to think `MainStatement` is false as formalized, or that the paper's result is
false. The paper's own argument for Prop. 3.10 carries over to the definitions in `Problem.lean`.
One step of it uses a deep theorem (Corollary 3.8); below I give a direct argument for that step.
What is missing is the **ExpSpace-hard problem the reduction starts from**. The paper does not
prove that problem hard; it cites the result. Neither cslib-frontier nor CSLib/Mathlib has
anything that could stand in for it.

## 1. What the paper's proof relies on

The proof of Prop. 3.10 (full version, App. B) says "We use the same reduction as in
Proposition 3.3". That reduction (§3, proof of Prop. 3.3) starts from **Proposition 6.1**:
containment of Boolean CRPQs of the form

    γ1() = x' —K→ y'   ⊆?   γ2() = ⋀_{j=1..p} x —L_j→ y

is ExpSpace-hard over a fixed alphabet. Prop. 6.1 (App. E.1) is proved only "by inspecting
[8, Proof of Lemma 8]" (Figueira), which in turn builds on the ExpSpace-hardness of CRPQ
containment [3, 16] and the 2^n-tiling problem. So the paper's proof is a short reduction from a
hardness result taken from the literature.

## 2. What the library offers, and why it is not enough

I searched cslib-frontier (`CslibFrontier/`, `results/`, the manual) and its dependencies:

* The only results about `Cslib.Complexity.EXPSPACE` are the definition, the inclusions
  `PSPACE ⊆ EXPSPACE` and `EXP ⊆ EXPSPACE`, closure under complement, and
  `PSPACE_ssubset_EXPSPACE` (`Classes/EXPSPACE.lean`, `Classes/EXPSPACE/Separation.lean`).
  **No problem is proved `EXPSPACE`-hard.** There is nothing on tiling problems, CRPQ or regular
  path query containment, regular-expression or NFA problems with intersection or squaring, or
  succinct or exponential-width encodings of space-bounded computations.
* The hard problems in the library are NP-hard ones, `TQBF` (`PSPACE`-hard,
  `Classes/Space/TQBF.lean`), `BoundedHalting`/`BoundedTermination` (`E`/`EXP`-hard) and `MAJSAT`
  (`PP`-hard). None of these can serve as the source of the reduction:
  * `TQBF` is in `PSPACE`, which is closed under polynomial-time reductions, and
    `PSPACE ⊊ EXPSPACE`.
  * `BoundedHalting` is in `EXP`, and `EXPSPACE ⊆ EXP` is not known (and not in the library).
* The library's generic reductions (Cook–Levin, about 2.5k lines; `TQBF`, about 2k lines on top
  of it) encode **polynomial-size** configurations as propositional formulas. ExpSpace-hardness
  needs configurations of width `2^(n^k)` encoded by **polynomial-size NFAs**, using binary cell
  addresses and a conjunction of `p` languages, one per address bit, to detect errors between
  vertically adjacent cells. None of that infrastructure exists.

`MainStatement` quantifies over every problem `A ∈ EXPSPACE enc` for every encoding `enc`. So a
proof must contain a complete **generic reduction** from an arbitrary `DSPACE(2^(n^k))` decider in
the library's machine model to the target problem, with:

1. **Encoding the computation.** The machine model is CSLib's `MultiTapeTM`: a read-only input
   tape with a clamped head, `k` work tapes, a write-only output tape, binary alphabet plus blank,
   and visited-cell space (`Cslib/Computability/Machines/Turing/MultiTape/Space.lean`). Each cell
   of a configuration row is encoded with its `n^k`-bit address. Each row needs a header (state,
   input head position, scanned symbols) so that consistency is local. Then one writes NFAs for
   `K` (well-shaped runs from the initial configuration on `enc a` to acceptance, framed by a
   fresh `#`) and for `L_1..L_p` (one per address bit, plus a shared disjunct for local errors).
2. **Correctness.** A word of `K` has no factor in `L_1 ∩ … ∩ L_p` iff it encodes the actual
   accepting run. Both directions need induction over rows against the exact semantics of
   `MultiTapeTM.step`, plus the space bound to show the run fits in rows of width `2^(n^k)`.
3. **Polynomial time.** The map `a ↦ δ_a` (explicit `NFAData` lists of polynomial size, encoded
   by `Spec.enc`) must be certified `ComputableInPolyTime` with the library's `fun_prop`/`polytime`
   machinery.

None of this is specific to the paper. It is the ExpSpace analogue of Cook–Levin, with
regular-language checking instead of CNF clauses. Judging by the library's existing generic
reductions, it would be a development of well over ten thousand lines, which I could not carry
out here.

## 3. The part the paper does prove carries over (sketch, not checked in Lean)

Let `δ` be the one-disjunct Boolean CRPQ `x' —K→ y' ∧ ⋀_{i=1..p} x —L_i→ y` with:

* `x', y', x, y` distinct;
* `K = # K₀ #`;
* `L_i = L_i⁰ ∪ {@_i}`, where `#` and the `@_i` are fresh letters;
* `p ≥ 1`, so `Γ.numAtoms = p + 1 ≥ 2`.

Claim: `δ` is strongly minimal (in the sense of `Problem.StronglyMinimal`) **iff**
`K ⊄ A*(L_1 ∩ … ∩ L_p)A*`, i.e. iff `γ1 ⊄ γ2`. In a path graph labelled `w`, an atom
`x —L→ y` holds iff the factor of `w` between the images of `x` and `y` is in `L`.

* **(⇐), as in the paper.** Pick `#u# ∈ K` with no factor in `⋂ L_i`. Let `ξ` be the expansion
  using `#u#` for `K` and `@_i` for each `L_i`.
  * *`ξ` is a core.* No proper sub-CQ of `ξ` is hom-equivalent to it, so `ξ` is its own core in
    the sense of `IsCoreOf`.
  * *Segments.* The `#u#` path is one segment, since its intermediate variables have in- and
    out-degree 1. Each `@_i` atom is a segment of its own, since `x` has in-degree 0 and `y` has
    out-degree 0. So `numSegments = p + 1`.
  * *Hom-minimality.* Take an expansion `ξ'` with a homomorphism `ξ' → ξ`. Because of the two
    `#` edges, the `K`-path of `ξ'` must map onto `#u#`, so it is `#u#`. All `L_i`-paths share
    the images of `x` and `y`. If all of them landed inside `#u#`, they would give a factor (not
    containing `#`, possibly empty) in `⋂ L_i`, which is impossible. So one of them uses an `@`
    edge, which forces `x ↦ x` and `y ↦ y`. Then every `L_i`-path is a single `@_j` edge with
    `@_j ∈ L_i`, so `j = i`. Hence `ξ' ≅ ξ`, which gives `HomEquiv`.
* **(⇒).** The paper goes through Corollary 3.8 (strongly minimal ⇒ minimal, a deep theorem).
  The following direct argument avoids it. Assume containment holds, and let `ξ = P ∪ Q` be any
  hom-minimal expansion, where `P` is the `#v#` path and `Q` the `L`-part.
  * *`ξ` is hom-equivalent to `P`.* Some factor `f` of `#v#` lies in `⋂ L_i`. The expansion
    `ξ'` that uses `f` for every `L_i` maps into `ξ`, so by hom-minimality `ξ → ξ'`. Also
    `ξ' → P`, by folding the `L`-paths onto the occurrence of `f`, and `P ⊆ ξ`. Hence `ξ` and
    `P` are hom-equivalent.
  * *The core `c` of `ξ` is a copy of `P`.* Take homs `g : P → c` and `h : c → P`. The map
    `h ∘ g` is an endomorphism of a simple directed path, so it is the identity. Hence `g` is
    injective and `g(P) ⊆ c` has `|P|` atoms. By the minimality in `IsCoreOf`, `|c| ≤ |g(P)|`,
    so `c = g(P)`.
  * *Conclusion.* `c` is a simple directed path of length at least 2 with empty output, so it has
    exactly 1 segment, and `1 ≠ p + 1`. So `δ` is not strongly minimal.

Together with Prop. 6.1 (`K`, `L_i` nonempty and ε-free, and the `#`/`@` padding), this gives
`a ∈ A ↔ IsYes q (δ_a)` for both `q = crpq` and `q = ucrpq`. `δ_a` has exactly one disjunct and
is trivially `WellFormed`. The only missing ingredient is a Lean proof of the hardness in Prop. 6.1
(Section 2).

## 4. Checks against the formalization

* The space measure behind `DSPACE` is **visited cells** (CSLib `RunPath.space`), not "ever
  nonblank". So the collapse noted in `results/arora-barak-2007.md`, where `EXPSPACE` would
  contain every decidable problem, does not apply. `EXPSPACE` is the standard class, and nothing
  makes `MainStatement` false for a modelling reason.
* The definitions of expansions, cores and segments in `Problem.lean` match the paper's on the
  queries used in the reduction, as the sketch in Section 3 shows.

None of Sections 2–4 has been checked in Lean; they are arguments on paper.
