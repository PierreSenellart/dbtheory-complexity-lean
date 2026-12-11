# Report: `MainStatement` (Theorem 5.15(2), first sentence) not proved

**Verdict: the library lacks something.** I stopped. I do not think the statement is false. The
missing pieces are a whole formalization program. They are not a gap that can be closed inside
this run. `scripts/check.sh` prints `CHECK FAILED: sorry is used`.

## What the paper's proof consists of

The full version (Theorem 5.17(1), proof of "Points 1–3") gives two steps:

1. A ⪯^edit-dist-repair for `(q, E)` exists iff some CQ over the symbols of `(q, E)` fits `E`.
2. "Existence of a fitting CQ for E … is coNExpTime-complete with an unbounded number of
   examples [CD15]".

Step 2 is not proved in the paper. It cites ten Cate and Dalmau (ICDT 2015, "The product
homomorphism problem and applications"). Their hardness proof in turn builds on Willard's
NExpTime-hardness of the product homomorphism problem (PHP): given `A₁,…,Aₙ` and `B`, decide
whether `∏Aᵢ → B`. That reduction encodes exponential-size tilings or computations into
products of polynomially many structures. It is long and intricate.

## What is checked in Lean

`Proof/RepairExistence.lean` builds without `sorry`. Its axioms are only `propext`,
`Classical.choice` and `Quot.sound`. It proves step 1 for the formal definitions:

- `Problem.exists_isCoreOf`: every finite example has a core, under the `IsCoreOf` of
  `Problem.lean`.
- `Problem.exists_perm_map_eq`: two repetition-free lists of the same length are related by a
  permutation of `ℕ`.
- `Problem.exists_editDistLE`: the formal edit distance between candidates is finite.
- `Problem.isYes_iff`:
  `IsYes inst ↔ inst.WellFormed ∧ ∃ q', inst.IsCandidate q' ∧ q'.Fits inst`.

`Proof.lean` imports this module. `main` is still `sorry`.

## Why the rest could not be done

`MainStatement` is `PolyTimeComplete (fun enc => {A | Aᶜ ∈ NEXP enc}) Spec.enc {i | IsYes i}`,
stated over the library's multitape Turing machines. Proving it needs three things.

1. **Hardness: every coNEXP problem, under any encoding, reduces to `IsYes`.** The library has
   no NEXP-complete or NEXP-hard problem at all. Its own inventory says so:
   `results/arora-barak-2007-exercises.md`, entry "2 §9": "No NEXP-completeness result exists;
   the deterministic analogue is `BoundedHalting` (EXP-complete)". `TMSAT` is only NP-complete,
   because its bounds are unary. So hardness would need:
   - (a) a generic NEXP-complete problem, such as nondeterministic bounded acceptance with a
     binary clock, adapting `TMSAT` and `BoundedHalting`;
   - (b) a formalization of the Willard / ten Cate–Dalmau reduction from that problem (or from
     an exponential tiling problem) to the PHP, and then to fitting existence;
   - (c) a polynomial-time Turing-machine implementation of the reduction in the library's
     `ComputableInPolyTime` framework, with its correctness proof.

   Item (b) is research-level formalization work that the paper itself does not contain. It is
   far beyond the scope of this task.
2. **Upper bound: the complement of `IsYes` is in `NEXP`.** This looks feasible, but it is
   substantial. It needs an exponential-time nondeterministic machine that builds an
   exponential-size product structure and guesses a homomorphism. The library offers padding
   tools such as `preimage_pad_mem_NEXP` and `setOf_mem_E_of_computableInPolyTime_pad`. I did
   not attempt it, because without item 1 it cannot lead to a proof of `MainStatement`.

## Is `MainStatement` true as formalized? (sketch, not checked in Lean)

I found no reason to think it is false. One formal choice is not covered by the paper's
one-line argument: candidates must have repetition-free answer variables. It does not break
either direction.

- **Upper bound.** By `isYes_iff`, the question is whether a safe CQ with repetition-free
  answer variables `x₁…x_k` fits `E`, using the symbols of `(q, E)`.
  - Let `(P, t)` be the product of the positive examples. If there are none, use the
    one-element structure with every fact over the symbols of `(q, E)`.
  - Let `A₀` be the structure on `adom(P) ⊔ {x₁,…,x_k}` that contains every fact whose image is
    in `P` under the map `h` that sends `xᵢ ↦ tᵢ` and fixes everything else.
  - Every candidate `q'` that is answered on all positives maps into `(A₀, x)`. Candidates are
    closed under conjunction with shared answer variables. So a fitting candidate exists iff
    every `tᵢ ∈ adom(P)` and `(A₀, x)` maps to no negative example.
  - `A₀` has exponential size, so the complement is in NEXP.
- **Hardness.** For arity `k = 0`, the repetition-free and safety conditions are vacuous. Fitting
  existence is then exactly the complement of the multi-target PHP for Boolean structures, so
  the ten Cate–Dalmau / Willard lower bound applies. This assumes their lower bound holds in
  the Boolean case, which I believe but did not re-verify from the source.

So the obstacle is the missing NEXP-hardness infrastructure. It is not a defect in the
statement or in the paper's result.
