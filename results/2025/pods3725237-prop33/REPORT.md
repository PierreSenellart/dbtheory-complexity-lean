# REPORT: Proposition 3.3 (non-redundancy of (U)CRPQs is ExpSpace-complete)

## Verdict

**What blocks the proof: the library lacks something.** The paper's proof of
Proposition 3.3 is a short argument on top of two results it only cites. The
DescriptiveComplexity library has neither of them, nor anything close:

1. **Upper bound.** The paper says: "The upper bound is trivial: for every
   atom we remove it and check equivalence." This needs the classical theorem
   that UCRPQ containment/equivalence is in EXPSPACE (refs. [3] Calvanese, De
   Giacomo, Lenzerini, Vardi and [16] Florescu, Levy, Suciu, cited without
   proof).
2. **Lower bound.** The paper uses "the construction of Proposition 6.1 for
   containment". Proposition 6.1 (full version, App. E.1) is a variation of
   [8, Lemma 8] (Figueira's EXPSPACE-hardness of CRPQ containment by a
   reduction from 2ⁿ-corridor tiling). Its proof is "by inspecting [8, Proof
   of Lemma 8, pp. 15–17]".

I found no CRPQ, regular path query, automata-containment or query-containment
material for regular languages in the library (searching for `crpq`,
`regular path`, `RPQ`). The library's EXPSPACE-complete problems are wide
machine acceptance (`dwideAcceptSpace_EXPSPACE_complete`,
`wideAcceptSpace_EXPSPACE_complete`) and wide corridor tiling
(`wideCorridor_EXPSPACE_complete`). So both cited results would have to be
proved in Lean from scratch, against the library's logical definition of
EXPSPACE (SO(PFP), equivalently `PSPACE.exp`) and its ordered relativized
first-order reductions.

**`MainStatement` is probably true.** I believe the formal statement is true,
and nothing I found suggests it is false as formalized. It is not proved.
`Proof.lean` is left as given (`sorry`), so `scripts/check.sh` does not pass.

## What a complete proof would need

### Membership: `wellFormed q ⊓ problem q ∈ EXPSPACE`, for both classes

- A decision procedure for UCRPQ containment under the semantics of
  `Problem.lean`: finite well-formed databases, variables mapped to nodes, and
  letters in ℕ.
- A proof of the expansion characterization (Prop. 2.1 of the paper) for this
  semantics.
- An EXPSPACE algorithm. The classical one goes through two-way automata
  running over linearized expansions, then complementation or a crossing-sequence
  argument (Vardi / Shepherdson). It yields doubly-exponential automata, whose
  emptiness is checked on the fly in exponential space.
- This algorithm has to be expressed either as an SO(PFP) definition over the
  word structures of `Spec.lean`, or as a first-order reduction to
  `WideAcceptSpace` / `WideCorridor`. The latter means writing a wide machine,
  carried in the instance, that runs the algorithm, and proving it correct.
- Removing each atom and checking both containments is then a first-order
  combination.

None of these pieces is in the library. The automata-theoretic part alone is a
substantial formalization.

### Hardness: every SO(PFP) problem `≤ʳᶠᵒ[≤]` the CRPQ problem (the UCRPQ problem follows)

- **The hardness of containment itself.** A formalization of Figueira's
  reduction from corridor tiling of width 2ⁿ to Boolean CRPQ containment
  `x —K→ y ⊆ ⋀ⱼ x —Lⱼ→ y`. This includes:
  - the strengthening of Prop. 6.1: no empty language, no ε, and the condition
    `A*LᵢA* ≠ ⋂ⱼ A*LⱼA*`;
  - the two further modifications of Prop. 3.3: `K := #·K·#`, and
    `Lᵢ := Lᵢ ∪ {@ᵢ}` with fresh letters `@ᵢ`.
- **The reduction as an interpretation.** The construction must be written as
  an ordered, relativized first-order interpretation from `WideCorridor` (whose
  columns are the subsets of the input universe) into the word structures of
  `Spec.lean`. The output must spell `ser Γ` exactly:
  - every variable, NFA state and letter written in binary, one position per
    digit, most significant digit first, with no leading zeros, and with role
    tags;
  - since FO(≤) has no BIT predicate, every name must be chosen so that its
    binary digits are first-order definable (for example `2ⁱ` for the i-th
    element).
- **Correctness.** A proof that the output spells the right word, and that the
  answer is preserved, on every finite nonempty input structure.
- **Complement.** Then `EXPSPACE_eq_coEXPSPACE` (non-redundancy is the
  complement of redundancy, and redundancy is where containment reduces).

### The paper's own argument

The part the paper does prove is the equivalence "δ is redundant iff the
K-atom query is contained in `⋀ x —Lᵢ→ y`". It is small by comparison and
looks correct, with two remarks:

- **A typo.** The text says "δ() is non-redundant iff x′ —K→ y′ ⫅ ⋀ᵢ x —Lᵢ→ y".
  Its two bullet points, and the direction of the reduction, show that it means
  "δ is **redundant** iff containment holds". That makes non-redundancy the
  complement of containment. This is harmless, because EXPSPACE is closed under
  complement (`EXPSPACE_eq_coEXPSPACE` in the library).
- **A sketch.** "It is easy to see that these modifications preserve all the
  properties needed for the containment problem to still be ExpSpace-hard."
  This is not argued. I believe it can be repaired, but it depends on the
  internals of [8].

I checked this argument informally against the semantics of `Problem.lean`. On
the empty database, removing the K-atom still leaves the variables `x, y`, so
the two queries agree there. Every database has finitely many nodes. The fresh
letters `@ᵢ` are natural numbers that occur in no other automaton. I found no
mismatch that would make `MainStatement` false.

## What I tried, and where I stopped

I read:

- `Problem.lean`, `Spec.lean` and their notes;
- the definition of `EXPSPACE` (`Exponential/Classes.lean`) and its hardness
  interface (`EXPSPACE_hard_of_sopfpDefinable`);
- the library's EXPSPACE-complete problems (`Problems/Wide/…`, which alone is
  about 99k lines);
- the paper's proof of Prop. 3.3 and of Prop. 6.1 (full version, §3.1 and
  App. E.1).

I stopped before writing any Lean. Both halves of the result rest on deep
results the library does not have:

- the EXPSPACE upper bound for UCRPQ containment;
- the EXPSPACE-hardness of CRPQ containment;
- for each of them, the first-order interpretation machinery into the binary
  word encoding of `Spec.lean`.

Measured by the size of the comparable developments already in the library
(the wide-machine and tiling files), formalizing them would take tens of
thousands of lines, well beyond what this run can complete. No `sorry`-free
partial result was produced.
