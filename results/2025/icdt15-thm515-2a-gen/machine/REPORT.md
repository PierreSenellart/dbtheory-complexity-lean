# Report: `MainStatement` not proved

**What blocks the proof: the library lacks something.** It has no NEXP-hard problem and no
generic NEXP-hardness machinery. The paper does not prove the hard half itself. It cites an
external result, [CD15] (ten Cate & Dalmau, *The product homomorphism problem and
applications*, ICDT 2015). Formalizing that result from scratch is out of reach for this
task.

I found no reason to believe `MainStatement` is false. Its formalization looks faithful,
and the paper's claim looks correct. `Proof.lean` is left unchanged, with its `sorry`, so
`scripts/check.sh` does not pass.

## What the statement reduces to (checked in Lean)

`Proof/Reformulation.lean` (not imported by `Proof.lean`) proves:

```lean
theorem Problem.isYes_iff (x : Instance) :
    IsYes x ↔ x.WellFormed ∧ ∃ q', x.Candidate q' ∧ x.FitsAbove q'
```

`editDist` takes values in `ℕ`, so a fitting candidate with `q ⊆ q'` and minimal edit
distance exists whenever any fitting candidate exists (`Nat.find`). The edit distance
therefore plays no role in the existence problem. This matches the paper's proof of
Theorem 5.17(1) (full version), which says the existence problem "coincides with existence
of a fitting CQ". Concretely:

* `q ⊆ q'` holds iff `q'` answers the canonical example `e_q`.
* So `x` is a yes-instance iff `x` is well formed and there is a safe CQ with
  repetition-free head that fits `(E⁺ ∪ {e_q}, E⁻)`.
* The direct product `P` of `e_q` with the positive examples decides this. A fitting CQ
  exists iff the tuple of `P` occurs in its facts (safety) and `P` maps homomorphically to
  no negative example. The head of `P` has no repetitions because `q.head.Nodup`.

## What a full proof would need

`MainStatement` = `PolyTimeComplete coNEXP Spec.enc {i | IsYes i}`. That has two halves.

1. **Upper bound** (the complement is in `NEXP Spec.enc`). The library has the right tool:
   `Cslib.Complexity.preimage_pad_mem_NEXP` turns an NP verifier on exponentially padded
   inputs into NEXP membership. The remaining work is substantial but routine:
   * a polynomial-time verifier, on the padded input, that builds the product `P` (of size
     at most `2^{O(n²)}`) and checks a guessed homomorphism `P → e⁻`, or checks that `P` is
     unsafe, or that the input is ill formed;
   * `fun_prop` / `polytime` certificates for that verifier;
   * correctness proofs relating it to `IsYes`.

   I did not carry this out, because the hardness half cannot be completed.

2. **Lower bound** (every coNEXP problem, for any encoding, reduces to `IsYes`). This needs
   coNEXP-hardness of CQ fitting existence, equivalently NEXP-hardness of the product
   homomorphism problem. The paper only cites [CD15] for it. The library has nothing to
   build on:
   * No problem is proved NEXP-hard or NEXP-complete. `grep` for `NEXP` finds only class
     inclusions, padding, `MIP ⊆ NEXP` and hierarchy results.
   * The closest results are `TMSAT` (NP-complete, unary bounds), `BoundedHalting`
     (EXP-complete, deterministic) and Cook–Levin (polynomial-size tableaux, about 2.3k
     lines).

   A proof would have to formalize, from scratch, in the library's multi-tape TM model:
   * (a) NEXP-hardness of a generic problem, such as TMSAT with a binary time bound;
   * (b) a reduction of exponential-time nondeterministic computations (directly, or via a
     2ⁿ×2ⁿ tiling problem with an exponential-size tableau) to the product homomorphism
     problem. This uses [CD15]'s gadgets: polynomial-size examples whose direct product
     encodes an exponential grid, and a negative example whose homomorphisms from that
     product are exactly the valid tableaux;
   * (c) correctness of the gadget in both directions;
   * (d) polynomial-time computability of the reduction map with respect to `Spec.enc`;
   * (e) a final step from fitting existence to `IsYes`, for example by taking `q` to be
     the CQ with one atom `R(z,…,z)` per relation symbol in the Boolean case, which every
     candidate contains.

   Steps (b)–(d) form a research-scale formalization, far larger than the existing
   Cook–Levin development. They could not be done within this task.

## Where progress stopped

* Done: the formal reformulation above (machine-checked) and the reduction analysis.
* Not done: neither half of `PolyTimeComplete`. Hardness is blocked by the missing
  NEXP-hardness infrastructure. That gap is the reason for stopping.
