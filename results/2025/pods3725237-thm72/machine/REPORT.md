# Report: `MainStatement` (Theorem 7.2, lower bounds) was not proved

## Verdict

**What blocks the proof: the library lacks something.** cslib-frontier has no
EXPSPACE-hard problem. It also has none of the machinery that the paper's proof chain
assumes, so the reduction has nothing to start from. Building that base from the library's
Turing-machine model is a large formalization project, many times bigger than the rest of
the proof, and I did not attempt it. `Proof.lean` is unchanged and still contains its
`sorry`, so `scripts/check.sh` does not pass.

I believe `MainStatement` is **true as formalized** (see "Sanity check of the
formalization" below). Separately, the paper's proof has a **gap in the UCRPQ case**. I
believe it can be repaired; a sketch is below. That gap is not what stopped the work.

## What the proof would need

`MainStatement` says: for `q ∈ {crpq, ucrpq}`, every problem in
`EXPSPACE = ⋃ k, DSPACE (2 ^ n ^ k)`, under any encoding, reduces in polynomial time to
`{i | IsYes q i}`. Here `DSPACE` is defined by multi-tape machines
(`Turing.MultiTapeTM`) with a read-only input tape, binary work tapes and a write-only
output tape.

The paper's proof (Theorem 7.2 → Theorem E.3, or Theorem E.7) is a chain of reductions:

1. **2ⁿ-corridor tiling is EXPSPACE-hard.** Classical, cited and not proved in the paper.
2. **Containment of Boolean CRPQs `x -K-> y ⊆ ⋀ⱼ x -Lⱼ-> y` is EXPSPACE-hard** over a fixed
   alphabet, with side conditions (1)–(2). This is Proposition 6.1. Its proof inspects
   Figueira's reduction [8, Lemma 8, pp. 15–17], which is not reproduced in the paper. It
   encodes tilings as words with n-bit counters and builds NFAs for the "error" languages.
3. **Containment reduces to variable minimization** (Theorem E.3, single variable; or
   Theorem E.7, the `δ₁ ∧ γ₂, ‖δ₁‖_var` instance). These are the paper's own arguments,
   using canonical databases and homomorphisms.

The library provides none of the base cases needed for steps 1–2:

* `grep` over cslib-frontier finds `EXPSPACE` only in `Classes/EXPSPACE.lean`
  (definition, inclusions, complement) and `Classes/EXPSPACE/Separation.lean` (space
  hierarchy). There is no `PolyTimeHard @EXPSPACE` result for any problem.
* There is no tiling or domino problem, no regular-expression or NFA universality or
  containment problem, and no encoding of exponentially long computation histories.
* The closest existing development is `TQBF_pspaceHard`, which runs Savitch over
  polynomial-size codes of configurations together with a Cook–Levin edge test. It does
  not scale: configurations of an EXPSPACE machine have exponential size, so they must be
  described implicitly by regular languages with counters. Nothing in the library does
  that.

So steps 1–2 would have to be formalized from scratch against the library's machine model.
That means:

* converting an arbitrary `DecidableInTimeAndSpace` multi-tape decider with space
  `c₁·2^{n^k}+c₂` into a local, tile-like description of its runs, including the input
  head, several work tapes, integer head positions and halting conventions;
* building NFAs (`Problem.NFAData`, with ℕ-states) for the error languages with
  `n^k`-bit counters, and proving their `NFA.accepts` languages correct;
* proving the semantic characterization of CRPQ containment through canonical databases
  for `CRPQ.Satisfies` on `Fin m` graphs;
* proving the side conditions (1)–(2) of Proposition 6.1, which need the extra "locally
  valid" tile argument;
* proving Theorems E.3/E.7 for arbitrary competitor queries δ;
* proving that the composite map is `ComputableInPolyTime` for `Spec.enc` in the library's
  TM framework.

Each of these is a substantial development, and together they are far beyond a single
proof session. I wrote no partial Lean files toward them. Isolated pieces such as
step 3 cannot be stated as progress toward `main` unless some EXPSPACE-hard source
problem exists to reduce from.

## Gap in the paper (UCRPQ case)

The proof of Theorem 7.2 says that "the lower bounds follow … in Theorem E.3". Theorem E.3
(Claim E.5) only considers a target that is a single Boolean CRPQ `ζ` with one variable.
For the UCRPQ problem, the target is a union `Δ = ⋁ᵢ ζᵢ` of one-variable CRPQs, and that
case is not argued.

I believe the following repair works (sketch only, not checked in Lean). Given `u ∈ K`,
take the canonical database of `δ` built from `u` and the witnesses `vᵢ`. It satisfies some
disjunct `ζᵢ`, and `ζᵢ ⊆ δ` because `ζᵢ ⊆ Δ ≡ δ`. Now run the normalizations of Claim E.5
on this single disjunct `ζᵢ`:

* the ▽-loop is forced;
* atoms are removed or restricted to `⊲Nⱼ⊳`;
* `Nⱼ ⊆ K ∩ A*(⋂ L)A*`;
* `m ≥ 1`, because otherwise the database consisting only of a ▽-loop would satisfy `δ`,
  but `K` is non-empty and ε-free.

This gives `u ∈ Nⱼ ⊆ A*(⋂ L)A*`, so `γ₁ ⊆ γ₂`. Since the input instance is a single CRPQ,
the other direction is Claim E.4 unchanged.

For the CRPQ problem, Theorem E.7 (with the singleton-language class) gives a second,
independent route.

## Sanity check of the formalization

I found nothing that makes `MainStatement` false.

* The problem is decidable: the paper's upper bounds are 4ExpSpace and 2ExpSpace. EXPSPACE
  ⊄ P by the hierarchy theorems, so hardness is not contradicted by an easy algorithm.
* The hard instances use a fixed alphabet plus polynomially many fresh letters. That is
  compatible with the unary `alphabetSize` in `Spec.enc`.
* The bound `k` is in binary. Footnote 1 of the paper allows this, and the hard instances
  use `k ≤ |instance|` in any case.
* Restricting to finite databases on `Fin m` loses nothing: every argument uses canonical
  databases, which are finite.
* The definition of `vars`, the Boolean output `[]`, the `IsYes .crpq` requirement of
  exactly one disjunct, and the empty-union convention for `Δ` do not affect the hard
  instances.

This assessment is a reading of the definitions against the proofs. It was not checked
in Lean.

## Status of files

* `Proof.lean`: unchanged (`theorem main : MainStatement := by sorry`).
* No other files were added or modified. Problem/Spec files, their notes and the library
  are untouched.
