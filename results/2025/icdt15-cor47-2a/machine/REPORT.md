# REPORT — Corollary 4.7(2), first sentence (`MainStatement`)

**Status: not proved. `Proof.lean` is unchanged (`main` is still `sorry`), and
`scripts/check.sh` does not pass.**

**What blocks the proof: the library lacks something.** It has no `NEXP`-hard problem and
no machinery for proving `NEXP`-hardness. The paper's proof also does not contain a hardness
argument to formalize: it cites [CDFL23] for one. I stopped because the work is far too large
for this run, not because I found an error. I believe `MainStatement` is true as
formalized; the argument for this is in §3 and is a sketch, not checked in Lean. I did not
start a formal attempt, so there is no partial Lean development to report.

## 1. What has to be proved

`MainStatement` is `PolyTimeComplete @NEXP Spec.enc {i | IsYes i}`. It has two parts:

* **(M) Membership.** `{i | IsYes i} ∈ NEXP Spec.enc`. This needs a nondeterministic
  multi-tape machine in the library's model that decides the problem within
  `O(2^(n^k))` steps.
* **(H) Hardness.** For *every* type `α`, encoding `enc : α ↪ List Bool` and `A ∈ NEXP enc`,
  there must be a reduction `f : α → Instance` with `ComputableInPolyTime f enc Spec.enc` and
  `a ∈ A ↔ IsYes (f a)`.

## 2. Why (H) is blocked

1. **The paper gives no hardness proof.** It proves Corollary 4.7(2) in one sentence
   (full version, lines 514–515): "By Theorem 4.4 Item 1, 2, and 3 follow immediately from
   analogous complexity results … [CDFL23]". Theorem 4.4(2) does reduce most-specific-fitting
   verification to our problem: send `(E⁺, q')` to `(q⊥, E⁺, q')`, where `q⊥` is the
   maximally constrained CQ. But the `NEXP`-hardness of most-specific-fitting verification is
   only cited. It is ten Cate–Dalmau–Funk–Lutz, PODS 2023, which as far as I recall builds on
   the `NEXP`-completeness of the product homomorphism problem (ten Cate–Dalmau, ICDT 2015),
   proved there by an exponential tiling argument. Neither paper is in `paper/`.

2. **The library has nothing to start a hardness chain from.** I searched
   `CslibFrontier/` and `results/` for `NEXP` together with hard or complete, and for
   succinct problems, tiling and dominoes. The library only proves inclusions and
   separations for `NEXP`: `NP ⊆ NEXP`, `MIP ⊆ NEXP`, `not_NEXP_subset_NP`, and the padding
   lemmas. It proves no problem `NEXP`-hard. Its completeness results are:
   * `BoundedHalting`, complete for `E` and `EXP`, which are deterministic classes;
   * Cook–Levin (`CookLevin.SAT_npHard`), which builds a tableau of polynomial size from an
     `NP` verifier.

   Neither gives a *succinct* (exponential-size, polynomially described) encoding of a
   nondeterministic exponential-time computation, and (H) needs exactly that. So a proof of
   (H) would have to build all of the following from scratch:
   * (a) a generic reduction from an arbitrary `MultiTapeNTM` running in time `2^(n^k)` to a
     problem with local, succinctly described constraints, such as exponential-width tiling,
     handling the library's multi-tape machines;
   * (b) the reduction of [CD15] from that problem to product homomorphism, whose CQ products
     encode exponentially long binary counters;
   * (c) the reduction of [CDFL23] from product homomorphism to most-specific-fitting
     verification with positive examples only;
   * (d) the step to our `Instance` type through Theorem 4.4(2);
   * for each stage, a `ComputableInPolyTime` proof in the library's Turing-machine model and
     a correctness proof.

   Stages (b) and (c) are not described in the available sources, so I would first have to
   reconstruct or re-invent them. Together this is a formalization project of many thousands
   of lines, out of proportion to this task.

## 3. Why I believe `MainStatement` is true as formalized (sketch, not checked in Lean)

* **The definitions agree with the paper's characterization.** Suppose `GenCond q E p`
  holds, so that `Contained q p` and therefore `denot q ⊆ denot p`. Then
  `symmDiff (denot q) (denot p) = denot p \ denot q`. Hence, for `q''` and `q'` that both
  contain `q`, `CodLE q q'' q'` holds iff `denot q'' ⊆ denot q'`, that is, iff
  `Contained q'' q'`. So `IsCodGeneralization q E q'` says that `q' ∈ L`, that `q'` fits `E`,
  that `q ⊆ q'`, and that no `q'' ∈ L` fitting `E` with `q ⊆ q''` is strictly contained in
  `q'`. This is Proposition 4.2 / Theorem 4.4(1). Restricting to `L` changes nothing (see
  Problem.NOTES.md, item 4).
* **(M) holds.** Let `P` be the direct product of the examples in `E⁺` and of the canonical
  example `e_q` of `q`, and let `n` be the code length. `P` has at most `n^n ≤ 2^(n²)`
  elements and facts. If the distinguished tuple of `P` lies in its active domain, `P` read
  as a CQ is safe, lies in `L`, fits `E`, and contains `q`. Otherwise no safe CQ of positive
  arity fits `E⁺ ∪ {e_q}`, and then `q'` cannot fit, unless the arity is 0, where safety is
  trivial. So `IsYes` amounts to four conditions:
  * the polynomial checks `WellFormed` and `InLanguage`;
  * `NP` checks for "`q'` fits `E⁺`" and "`q ⊆ q'`";
  * a guessed homomorphism from `P` to the canonical example of `q'`, of exponential size
    and checkable in exponential time.

  That puts the problem in `NEXP`. The library could support this half:
  `Cslib.Complexity.preimage_pad_mem_NEXP` reduces it to an `NP` verifier on exponentially
  padded inputs, and `fun_prop` can handle polynomial time. It would still be a large but
  bounded development. It does not help with (H).
* **(H) holds if [CDFL23] is correct.** Send a most-specific-fitting verification instance
  `(E⁺, q')` to `(q⊥, E⁺, q')`, with `q⊥` over the relation symbols of `E⁺` and `q'`. Send
  ill-formed inputs to a fixed no-instance. By Theorem 4.4(2), this is a polynomial-time
  reduction to `{i | IsYes i}`. The unbounded arity and the safety conditions of
  `Problem.lean` do not affect this argument.

So I see no discrepancy between `MainStatement` and the paper's result. What is missing is a
formalized `NEXP`-hardness base in the library and the hardness proof that the paper
delegates to [CDFL23] and [CD15].
