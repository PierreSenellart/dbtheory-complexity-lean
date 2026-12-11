# Report: `theorem main : MainStatement` was not proved

**Blocker: the library lacks what the hardness half needs.** The library has no NEXP-hard or
coNEXP-hard problem and no machinery for building one. The paper does not supply the missing
argument either: Corollary 4.7(1) is proved by citing [CDFL23]. Building the hardness proof
from scratch is a large formalization project of its own, far beyond what this task can add.

I do **not** claim that `MainStatement` is false. I believe it is true as formalized; the
argument is in §2. That argument is a sketch and was **not** checked in Lean.

`Proof.lean` is unchanged and still ends in `sorry`, so `scripts/check.sh` does not pass. No
auxiliary files were added.

## 1. What the paper's proof uses

The paper's whole proof of Corollary 4.7(1) is: "By Theorem 4.4 Item 1, [this follows]
immediately from analogous complexity results for the existence [...] problem for
most-specific fitting CQs [CDFL23]."

* Theorem 4.4(1) says the ⪯^cod-generalizations for `(q,E)` are exactly the most-specific
  fitting CQs for `(E⁺ ∪ {e_q}, E⁻)`. This part is elementary and could be formalized.
* The cited result is that existence of a most-specific fitting CQ is coNExpTime-complete
  (ten Cate, Dalmau, Funk, Lutz, PODS 2023). Its proof is in neither `paper.txt` nor
  `full-version.txt`. The hardness comes from the NExpTime-hardness of the *product
  homomorphism problem*: given `I₁,…,Iₙ` and `J`, does `I₁ × … × Iₙ → J` hold? (ten Cate and
  Dalmau, ICDT 2015; also Willard.) That in turn is proved by encoding exponential-size tilings
  or computations.

## 2. Why I believe `MainStatement` is true as formalized (sketch, not checked in Lean)

Let `x = (q, E⁺, E⁻)` be well-formed. Let `P` be the CQ whose canonical example is
`e_q × ∏_{e ∈ E⁺} e`, with pairs of values coded as natural numbers.

* **Existence reduces to one candidate.** If some `q'` satisfies `GenCond`, then:
  - `e_q ∈ denot q ⊆ denot q'`.
  - `P` is a candidate. Its atoms use only symbols of `q`. It is safe, because the image of a
    body atom of the safe `q'` that contains answer variable `yᵢ` is a fact of `P` containing
    the `i`-th answer value.
  - `P` fits `E`: it maps to every positive example by projection, and a homomorphism
    `P → J` for a negative `J` would give `e_{q'} → P → J`.
  - `q ⊆ P` holds through `P → e_q`.
  - Since `q` is contained in every candidate satisfying `GenCond`, `CodLe` between two such
    candidates is plain containment of `denot`. Every such `q'''` contains `P`, because
    `e_{q'''} → P`. So no `q'''` has `CodLt q''' P`, and `P` is a ⪯^cod-generalization.

  Hence `IsYes x` iff `x` is well-formed, `P` is safe, and `P` maps to no negative example.
* **Membership.** The complement is: not well-formed, or `P` unsafe, or `P → J` for some
  `J ∈ E⁻`. `P` has at most `2^{O(n log n)}` facts, so the complement is in NExpTime: compute
  `P`, guess a negative example and a homomorphism, check it. In the library this route would
  go through `Cslib.Complexity.preimage_pad_mem_NEXP` (`Classes/Padding.lean`). That needs an
  NP verifier on padded inputs, and its polynomial-time computability must be proved with
  `fun_prop`/`polytime`. This half is laborious but looks feasible.
* **Hardness.** Take `q` Boolean (`k = 0`) with one variable and a loop atom for every symbol.
  Then `e_q × ∏E⁺` is homomorphically equivalent to `∏E⁺`, and safety is trivial. So the
  product homomorphism problem with one target (`E⁻ = {J}`) reduces to the complement of
  `IsYes`. Its NExpTime-hardness makes `IsYes` coNExpTime-hard. The schema and arity
  conventions of `Problem.lean` (Remark 3.1, unfixed `k`, tuples outside `adom`) do not affect
  this.

I found no mismatch between the formalization and the paper that would make `MainStatement`
false.

## 3. What the library lacks

`PolyTimeHard (fun enc => {A | Aᶜ ∈ NEXP enc}) Spec.enc {i | IsYes i}` requires a
polynomial-time reduction from every problem whose complement is in `NEXP`, under every
encoding. The library has no starting point for this:

* No NEXP-complete or NEXP-hard problem exists. The audit
  `results/arora-barak-2007-exercises.md`, row "2 §9", says verbatim: "Not located. No
  NEXP-completeness result exists; the deterministic analogue is `BoundedHalting`
  (EXP-complete)". A search for `PolyTimeHard @NEXP`, `PolyTimeComplete @NEXP`, `coNEXP` and
  tiling or succinct problems found nothing.
* The Cook–Levin development (`CookLevin/Tableau.lean`, `Correctness.lean`, about 2300 lines)
  is not succinct. `tableau tm u L T` is an explicit CNF with variables `holds t φ` for every
  time `t ≤ T` and every window position. It holds for any `T`, but with `T = 2^{n^k}` it has
  exponential size, so it gives no polynomial-time reduction. Its features for head positions
  and global state also do not split into the local `(time, cell)` tiles that a product
  encoding needs.

A complete proof would have to build all of the following from scratch:

1. A succinct, local tableau characterization of acceptance by the library's nondeterministic
   multi-tape machines (`NTIME enc (2^{n^k})`, via `exists_verifier_of_mem_NTIME`) within
   exponential time. Grid cells would be indexed by binary row and column coordinates, with
   tiles in a fixed finite set, and there would be a proof that local tilings correspond to
   accepting runs.
2. An encoding of such tilings as a product homomorphism instance. Positive examples would be
   two-element "bit" structures, one per coordinate bit. Successor would be expressed by one
   relation symbol per carry position. There would be unary symbols fixing the input row and
   the accepting condition, and one target `J` over the tiles. This needs a proof that
   `∏Iᵢ → J` iff such a tiling exists.
3. Polynomial-time computability of the whole reduction, `a ↦ Problem.Instance`, with respect
   to `enc` and `Spec.enc`, proved with the library's `ComputableInPolyTime` automation.
4. The product and homomorphism facts used above (Lemma 2.2, Chandra–Merlin in the form of
   `Problem.Answers`) and the characterization of §2.
5. The NExpTime membership proof of §2.

Items 1–3 amount to proving a new NEXP-completeness theorem in the library, which its own
audit lists as missing. They would also have to reconstruct an argument the paper only
cites. This is several thousand lines of new development.

## 4. What was done

* I read the paper's Section 3 and Section 4.1 (Proposition 4.2, Theorem 4.4,
  Corollaries 4.5 and 4.7), `Problem.lean`, `Spec.lean` and their notes.
* I checked the formal definitions against the paper and derived the characterization in §2.
* I surveyed the library for usable infrastructure:
  - `Classes/EXP.lean` for the `NEXP` definitions.
  - `Classes/Padding.lean` for padding into `NEXP`, which would serve the membership half.
  - `Problems/BoundedHalting.lean`, which is EXP-complete only, deterministic.
  - `CookLevin/*`, which gives polynomial-size tableaux only.
  - The results audit, which confirms that NEXP-completeness is absent.
* No Lean code was written. Progress stopped at the hardness half, which has no foundation in
  the library or the paper. I did not start the membership half or the characterization lemma,
  because without hardness they cannot lead to `CHECK PASSED`.
