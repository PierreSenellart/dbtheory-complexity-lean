# Report: Proposition 3.3 (non-redundancy of (U)CRPQs is EXPSPACE-complete)

**Outcome: stopped without a proof.** `scripts/check.sh` prints `CHECK FAILED: sorry is used`,
and `Proof.lean` is unchanged.

**What blocks the proof:** *the library lacks something*. This also overlaps with *genuinely
stuck*. I found no reason to think `MainStatement` is false or that the paper's result is wrong.
Both halves of the completeness claim rest on results that the paper only cites, and the library
has nothing for either one. Each would have to be formalized from scratch, down to native Turing
machines, before `main` could be proved. That is far beyond what I could complete here. The one
step of the proof that the paper actually argues has been checked in Lean (see below).

## Is the formal statement right?

I checked `Problem.lean` and `Spec.lean` against the paper and found no discrepancy that would
make `MainStatement` false.

- The semantics agrees with the paper: databases are finite, letters are natural numbers, and
  the queries are Boolean or have outputs.
- In the hardness instance the paper builds, `δ` is a single Boolean CRPQ. So the
  `crpq` value of the fixed part, which requires `Γ.length = 1`, is covered by the same
  reduction.
- Membership for the `ucrpq` value needs the arity check `WellFormed`, which is polynomial.

I therefore believe `MainStatement` is true.

## What the paper proves, and what it cites

The paper's proof of Proposition 3.3 has three parts:

1. **Upper bound** ("trivial"). For each atom, remove it and test equivalence. This relies on
   UCRPQ containment being in EXPSPACE, a cited result (Calvanese et al.; Florescu et al.) that
   is not proved in the paper.
2. **Lower bound.** This uses Proposition 6.1 (EXPSPACE-hardness of
   `x —K→ y ⫅ ⋀ⱼ x —Lⱼ→ y`). The appendix proves Proposition 6.1 by "inspecting
   [8, Proof of Lemma 8]" (Figueira's reduction from 2ⁿ-tiling). Neither the construction nor
   its correctness is given in the paper.
3. **The paper's own step.** It modifies `K` and the `Lᵢ` (`K ↦ #K#`, `Lᵢ ↦ Lᵢ ∪ {@ᵢ}`) and
   shows that `δ = x' —K→ y' ∧ ⋀ᵢ x —Lᵢ→ y` is non-redundant iff the containment fails.

## What was checked in Lean

`Proof/RedundancyCore.lean` (not imported by `Proof.lean`) formalizes step 3 in the semantics
of `Problem.lean`. It compiles with no `sorry`, and its axioms are only `propext`,
`Classical.choice` and `Quot.sound`. To check it, run `lake env lean Proof/RedundancyCore.lean`.

The main theorem is `RedundancyCore.nonRedundant_delta_iff`. It takes:

- `δ = delta K Ls`, with variables `0 —K→ 1` and `2 —Lᵢ→ 3`;
- the hypothesis `Ls ≠ []`;
- the paper's side conditions:
  - every word of `K` contains the letter `sharp`;
  - `sharp ≠ at_ i`;
  - `Lᵢ` accepts `[at_ i]`;
  - `Lⱼ` rejects `[at_ i]` for `i ≠ j`;
  - no `Lᵢ` accepts `ε`.

It states:

    UCRPQ.NonRedundant [delta K Ls] ↔ ¬ Covered K Ls

Here `Covered K Ls` means that every word of `K` has a factor accepted by all the `Lᵢ`. That is
the containment `x' —K→ y' ⫅ ⋀ᵢ x —Lᵢ→ y`, read on words.

The proof follows the paper's three bullet points:

- **`K` cannot be removed.** Build a database containing only `@ᵢ`-edges, which has no
  `#`-edge.
- **If some `Lⱼ` is redundant, the containment holds.** Use the database made of the line of a
  word `u ∈ K` plus edges `@ᵢ` (`i ≠ j`) from `|u|+1` to `|u|+2`. The `Lⱼ`-atom cannot use
  an `@ᵢ`-edge, so it lands on the line, and all the `Lᵢ` then read the same factor.
- **The containment makes `L₁` redundant.** Remove `L₁` and map `2, 3` onto the ends of the
  factor.

So the paper's own argument is sound in this formalization. It needs condition (1), that no
language contains `ε`, which Proposition 6.1 provides.

## What is missing (where progress stopped)

To turn this into `theorem main : MainStatement`, two large developments are still needed. The
library has neither.

**(A) Hardness.** This must hold for every `A ∈ EXPSPACE enc`, for every encoding `enc`.
1. A polynomial-time map (in the library's `ComputableInPolyTime` sense, on multitape
   machines) is needed. It must send `a` to NFAs `K, L₁…L_p` satisfying the side conditions
   above, such that `a ∈ A ↔ ¬ Covered K Ls`.
2. This is a generic reduction from the computations of a `2^{n^k}`-space deterministic
   machine. The library's model has a read-only input tape and several work tapes.
3. Configurations are encoded as words with exponential binary cell counters. `K` describes
   well-formed accepting computations. The `Lᵢ` detect errors bit by bit (Figueira's
   construction, or a direct encoding of the machine).
4. Then come the correctness proof (computation ↔ word of `K` with no error factor) and the
   polynomial-time certificate for building the NFAs.
5. The library contains **no EXPSPACE-hard problem at all**: no tiling, no succinct problem,
   and no generic exponential-space tableau. Its closest analogue, `TQBF_pspaceHard`
   (Savitch formula plus a Cook–Levin edge test), does not transfer to regular languages.

**(B) Membership.** Non-redundancy of an arbitrary UCRPQ must be decided by a native machine
within space `2^{n^k}`.
1. Since `Γ ⫅ Γ.removeAtom i j` always holds, this means deciding `removeAtom ⫅ Γ` for every
   atom, i.e. UCRPQ containment in EXPSPACE.
2. This requires the expansion/canonical-database characterization of containment.
3. It also requires a finite, compositional abstraction of how the disjuncts of `Γ` can map
   into an expansion of the other query. This abstraction has exponential-size "types" and
   doubly exponentially many of them.
4. An exponential-space search over it is then needed, for example through the library's
   Savitch / `SavitchWalk` machinery with a polynomial-time edge test on exponentially long
   states, followed by the space bound in `DSPACE enc (2 ^ n ^ k)`.
5. None of the automata-theoretic or CRPQ theory exists in the library.

Either (A) or (B) alone is a formalization of several thousand lines, with substantial
Turing-machine-level engineering. I stopped after checking the paper's own step and confirming
that these components are absent from cslib-frontier and its dependencies.
