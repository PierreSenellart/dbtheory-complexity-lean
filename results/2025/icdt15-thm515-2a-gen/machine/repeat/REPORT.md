# REPORT: `MainStatement` was not proved

**What blocks the proof: the library lacks something.** It has no NEXP-hardness or
coNEXP-hardness result of any kind. Building one from scratch in the library's Turing-machine
model, and then formalizing the paper's chain of reductions, is far more than this task can
deliver. Nothing indicates that `MainStatement` is false. The argument below suggests that it
is true as formalized.

`Proof.lean` still contains `sorry` in `main`, so `scripts/check.sh` does **not** print
CHECK PASSED. The verified partial work is in `Proof/Semantics.lean`, which has no `sorry`.

## What `MainStatement` asks for

`PolyTimeComplete (coNEXP) Spec.enc {i | IsYes i}` has two parts:

1. **Membership:** `{IsYes}ᶜ ∈ NEXP Spec.enc`. This needs an explicit `MultiTapeNTM` that
   decides the complement in time `c₁·2^(n^k)+c₂`.
2. **Hardness:** for every `α : Type`, every encoding `enc`, and every `A` with
   `Aᶜ ∈ NEXP enc`, we need a reduction `A ≤ₚ IsYes`. Each reduction must be shown
   `ComputableInPolyTime` in the library's model.

## The paper's proof and what it relies on

Theorem 5.15 / 5.17 reduces everything to *fitting existence* for CQs:

- A ⪯^edit-dist-generalization for (q, E) exists iff some CQ fits (E⁺ ∪ {e_q}, E⁻).
- Fitting existence is coNExpTime-complete by [CD15] (ten Cate–Dalmau, *The product
  homomorphism problem and applications*, ICDT 2015).

That result in turn rests on the NExpTime-completeness of the *product homomorphism problem*
("does A₁ × … × Aₙ → B?"). Its hardness proof reduces an exponential tiling problem to it,
using products of small structures as binary counters. The tiling problem is NExpTime-hard by
the textbook simulation of nondeterministic exponential-time machines.

## What is in the library and what is missing

The library (`/srv/dcexp/lib/arm2-study/cslib-frontier`) provides:

- `NEXP`, `NTIME`, `PolyTimeComplete`, polynomial-time reductions;
- the EXP-complete *deterministic* `BoundedHalting`, which has a binary clock;
- Cook–Levin, NP-completeness of `TMSAT`, and many NP-complete problems.

It has **no NEXP-complete or coNEXP-complete problem**. Its own results inventory says so
explicitly (`results/arora-barak-2007-exercises.md`, row "2 §9": "No NEXP-completeness result
exists"). It also has no tiling problem, no product homomorphism problem, and no
homomorphism or CQ machinery tied to Turing machines.

A proof of `MainStatement` would therefore have to build all of the following:

1. **A generic NEXP-hard problem.** For example, a nondeterministic analogue of
   `BoundedHalting` with a binary clock, or exponential square tiling. Its hardness has to be
   proved against arbitrary `MultiTapeNTM`s.
2. **A succinct reduction from (1) to exponential tiling or a similar problem.** This is an
   exponential-size analogue of the Cook–Levin tableau. Because the output must have
   polynomial size, the tableau's local constraints must be described uniformly. The
   library's Cook–Levin proof (≈2300 lines) only builds explicit polynomial-size tableaux.
3. **The ten Cate–Dalmau construction from tiling to the product homomorphism problem,**
   with its correctness proof. This is a multi-page combinatorial argument about products of
   structures.
4. **Reductions to `IsYes`.** First from product homomorphism to the complement of fitting
   existence, then to generalization existence; see the sketch below.
5. **Polynomial-time computability proofs** (`ComputableInPolyTime`) for every reduction in
   (2)–(4), against `Spec.enc` and the intermediate encodings.
6. **Membership:** an exponential-time NTM for `{IsYes}ᶜ`. It checks well-formedness, builds
   the (exponential-size) product of the positive examples, checks safety, and guesses and
   verifies a homomorphism into a negative example. It needs time bounds proved in the
   library's model.

Items (1)–(3) are a substantial research-level formalization in their own right. Each is at
least comparable to the library's whole Cook–Levin development. I judged that they could not
be completed here, so I stopped rather than leave a partial proof skeleton full of `sorry`s.

## Why I expect `MainStatement` is true as formalized (sketch, not checked in Lean)

The edit distance plays no role in existence. This part **is checked in Lean** in
`Proof/Semantics.lean`, with no `sorry`:

- `Problem.isYes_iff`: `IsYes x ↔ WellFormed x ∧ ∃ q', Candidate q' ∧ FitsAbove q'`.
  The value of `editDist` is a natural number, so a candidate minimizing it exists.
- `Problem.CQ.contained_iff`: `q ⊆ q'` iff `q'` answers the canonical example `e_q`.
- `Problem.isYes_iff_fits`: `IsYes x` iff `x` is well-formed and some candidate CQ fits
  `(e_q :: E⁺, E⁻)`.

The remaining steps are a **sketch only, not checked in Lean**. Let P be the direct product of
`e_q` and the positive examples. The tuple of P has no repeated entries, because the head of q
has none. Then a candidate fits iff two conditions hold:

- every tuple entry of P lies in `adom(P)`;
- P does not map homomorphically to any negative example.

This gives membership in coNEXP, as in item 6 above.

For hardness, take the product homomorphism problem with Boolean structures over a fixed
schema S, assuming [CD15]'s hardness holds there (I did not check [CD15] itself). Map an
instance to the Boolean query q⊥ :- {R(z,…,z) : R ∈ S}. Every Boolean CQ over S maps into
`e_{q⊥}`, so adding `e_{q⊥}` as a positive example does not constrain anything. The
generalization exists iff some Boolean CQ fits E, which holds iff `¬(ΠE⁺ → e⁻)` for every
negative example e⁻.

I found no discrepancy between the formalization and the paper that would make
`MainStatement` false. Two edge conventions were checked against the sketch above and cause no
problem: ill-formed inputs count as no-instances, and candidate heads must have no repeated
variables.

## Files

- `Proof/Semantics.lean`: the verified lemmas above. It is imported by `Proof.lean`.
- `Proof.lean`: `main` is still `sorry`. The task cannot be completed for the reasons above.
