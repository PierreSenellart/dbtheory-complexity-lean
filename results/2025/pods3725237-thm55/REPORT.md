# Report: `theorem main : MainStatement` not proved

**Outcome: stopped, genuinely stuck because of the size of the proof.** I found no reason to
believe that `MainStatement` is false, either as formalized or in the paper. I did not prove
it, and `Proof.lean` is unchanged. It still has its `sorry`, so `scripts/check.sh` cannot print
CHECK PASSED. I did not run it in this state. This report says what I checked, why the proof is out of reach as one piece of work,
and where the paper's own proof would need repairs before it could be formalized.

None of the four blocking categories fits exactly. The closest are "genuinely stuck" and
"the paper's proof has gaps". The gaps listed in §3 all look repairable, but they add to the
work. I make no claim that anything is false.

## 1. What `MainStatement` asks for

`Complete (PiP 2) (Spec.wellFormed ⊓ Spec.problem)` has two parts.

* **Membership**: `PiSODefinable 2`. This needs one explicit second-order sentence `∀R̄ ∃S̄ φ`
  (with `φ` first-order) over the vocabulary `Spec.L`. It must agree with
  `wellFormed ⊓ problem` on *every* finite structure, junk included. On a structure,
  `problem` means: the instance that `Spec.readOn` reads off it is a yes-instance of
  `Problem.IsYes`. In that instance, variables and letters are binary names written on the
  `posLt` ruler.
* **Hardness**: `CofinalHard`, i.e. every `PiP 2` problem reduces to the target by a
  relativized ordered FO reduction (`≤ʳᶠᵒ[≤]`). In practice this means an FO interpretation
  from `QBFPi 2` (the library's Π₂ᵖ-complete problem) into the `Spec` encoding (ruler, bits
  of variable names, `plusAt` / `altAt` / `altOcc` factors, unary `kMark` / `arityMark`),
  with a correctness proof that goes through `Spec.readOn`.

## 2. Checks for a counterexample (none found)

* **An order-free reduction would make the statement false, but hardness uses ordered ones.**
  A well-formed output needs `posLt` to be a strict linear order on the positions. A finite
  linear order has no nontrivial automorphism. So an *order-free* interpretation applied to
  a pure set of size `n ≥ 2` (positive dimension) produces no positions at all. The output is
  then trivial: every SRE is empty, hence ill-formed. Its answer becomes FO-definable in `n`,
  which rules out a reduction from EVEN (a member of `PiP 2`).

  I checked how hardness is defined in `Hierarchy.lean`. `CofinalHard` quantifies over
  `≤ʳᶠᵒ[≤]` reductions, which may use a linear order. So this argument does not apply. (It is
  a sketch, not checked in Lean.)
* **Edge cases of `Problem.lean` / `Spec.lean`**: none of them changes the answer relative to
  the paper. I looked at:
  * the empty database (`N = 0`) and 0-ary queries;
  * the empty union;
  * a wrong arity, empty SREs and empty sums (all no-instances);
  * the caps on the arity and on `k`;
  * `Δ` using arbitrary regular expressions over `A`, including ones whose language contains
    ε or is empty.
* **Size of the instance read off an arbitrary structure.** For a structure with `n`
  elements:
  * names have at most `n` bits;
  * there are at most `n` disjuncts and `n²` (disjunct, atom) pairs;
  * SREs have length at most `n`;
  * the arity and `k` are at most `n`.

  So the instance has size polynomial in `n`, and Π₂ᵖ membership does not fail because of the
  encoding.

## 3. The paper's proof, and what it would take to formalize it

**Upper bound** (proof of Thm 5.5 in the paper, lines 1014–1023 of `full-version.txt`). It
relies on:

* Prop. 2.1: containment through expansions and homomorphisms;
* Prop. 5.2 and Lemma 5.3: the maximal under-approximation `App`. Lemma 5.3 bounds the
  contraction length and the refinement length (Appendix D.1), and shows that membership
  `δ ∈ ΔApp` can be tested in NP;
* Claim 5.6: the small-counterexample property;
* the NP test from [9, Thm 4.2].

Writing this as a `PiSODefinable 2` witness has three parts:

1. formalize all of the above against `Problem`'s semantics (`PathLabel`, partial
   assignments, lists of atoms);
2. encode objects of polynomial size as relations of bounded arity over the universe: the
   universally guessed expansion `ξ`, and the existentially guessed `δ`, refinement `ρ`,
   `η`, homomorphisms, contraction maps and expansion `ξ'`;
3. prove that the FO kernel is correct with respect to `Spec.readOn` on every structure.
   This includes comparing variable names bit by bit along the ruler, and handling merged
   ranks.

**A repair is needed first.** The paper says that `ΔApp` uses only concatenations of `a⁺`,
`a₁+⋯+aₘ` and `A*`. That is not literally true. Refinements use sublanguages `A_L[q, q']` of
the NFAs, and for `a⁺` one of them is `a*`, which contains ε. Claim 5.6 has to be extended to
such atoms. I believe the extension works (its "duplicate an `a`-edge" argument also works for
`a*`), but it must be stated and proved.

**Lower bound** (Cor. 6.4(3)). It combines:

* Lemma 6.3 in its UCRPQ form, whose proof uses Prop. 3.6 and Cor. B.4 on segments;
* Lemma E.17, strong canonization for SREs;
* the Π₂ᵖ-hardness of containment of CRPQ(SRE) from [9] (Figueira et al., KR 2020). The paper
  cites this result and does not prove it, and its reduction is not in `paper/`.

Two more obstacles:

* The paper's reductions are polynomial-time, and Lemma 6.3 works with an oracle. The library
  needs FO reductions.
* Lemma E.17 removes "locally redundant" atoms one after another. That is a sequential
  polynomial-time process, not a first-order one. An FO reduction would have to be a direct
  composite from `QBFPi 2`, built so that its instances have no locally redundant atoms to
  begin with. That means reconstructing [9]'s reduction and re-proving canonization for its
  particular output.

**Estimated scale.** The library's whole QBF development is about 1,600 lines, and the CQ
tutorial (NP-completeness of CQ containment) is about 1,700 lines. This theorem needs much
more: formalizing most of Sections 2, 3.6, 5.2 and 5.3 and Appendices B, D.1 and E.4, plus a
Π₂ᵖ-hardness proof from outside the paper, plus a Π¹₂ sentence and an FO interpretation over a
binary-name encoding. My rough estimate is tens of thousands of lines of Lean. I judged that I
could not finish it here, and that a partial attempt could not pass `check.sh`, so I stopped
rather than leave half-built modules behind.

## 4. Where progress stopped

* No auxiliary files were added. `Problem.lean`, `Spec.lean`, their notes and the library are
  untouched.
* What I did: I read the problem, the spec, the library's class and hardness definitions
  (`Complexity.lean`, `Hierarchy.lean`), the QBF development (to see what a membership and
  hardness proof looks like there), and the relevant parts of the paper. These are Thm 5.5,
  Claim 5.6, Lemma 5.3, Lemma 6.3, Thm E.7 and Lemma E.17, and they show which proofs the
  result depends on.
* A first step for anyone continuing: formalize Prop. 2.1 (UCRPQ containment through
  expansions) and Claim 5.6 against `Problem`'s semantics. Both halves of the proof depend on
  them, and they are self-contained.
