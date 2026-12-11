# Report: `MainStatement` (Theorem 4.2, s = 3, r = 2) was not proved

`Proof.lean` is unchanged and still ends in `sorry`, so `scripts/check.sh` does not
pass. No Lean development was attempted beyond reading `Problem.lean`, `Spec.lean`, their
notes, the library documentation and the paper.

## Verdict

**The blocker is a gap in the paper's proof that I could not repair**: the NP membership
half, together with an only-sketched soundness argument for the hardness half. On top of
that, the size of what remains is far beyond what this session could produce.

I found **no counterexample**. I believe `MainStatement` is true as formalized, and I did not
find any formalization choice (in `Problem.lean` or `Spec.lean`) that makes it false. Nothing
below was checked in Lean. Every argument is a pen-and-paper sketch.

## 1. NP membership: a real gap ("Membership in NP is straightforward")

`MainStatement` is `NP.Complete (wellFormed ⊓ problem)`. Membership needs an ∃SO
definition, i.e. a polynomial-size certificate: the list `Γ` and the up to two intermediate
trees for each pair. The paper gives no argument beyond "straightforward" (Section 3.1,
after Theorem 4).

* For `s = 1` it *is* straightforward. A match is injective, so `|body| ≤ |t|` and
  `|head| ≤ |t⋆|`.
* For `s = 3` this argument fails. A head is bounded only by the size of the
  **intermediate** tree it is matched in. That tree is bounded only by the size of the
  heads, so the reasoning is circular. Nothing in `Problem.IsYes` bounds `Γ`. Solutions with
  arbitrarily large transformations certainly exist. For example, take
  `A : x ⇝ g(x, K)` with a huge constant tree `K`, and `B : g(Y, Z) ⇝ Y`, which deletes
  `K` again. What is missing is a proof that a small solution exists whenever any solution
  does. The paper itself warns that intermediate trees can become exponentially large.
* What is easy: if both transformations of `Γ` are used as the *last* step of some
  derivation, both heads are at most the size of the input. Then all bodies and all
  intermediate trees are polynomial, since `|tₖ₊₁| ≤ |tₖ| + |head|·(|tₖ| + 1)`.
* What is not easy: the case where one transformation `A` is never used last. Its head
  can then be large, and the body of the other transformation `B` can be large too, as
  long as `B` only ever matches inside instances of `A`'s head. A repair would need a
  pruning lemma. It would replace the "uninspected" large constant subtrees of `A`'s head
  (and the matching parts of `B`'s body) by fresh leaves, through an injective
  tree-to-fresh-label substitution, so that the tree-variable equalities (match
  condition 3 and cross-condition 2(ii)) are preserved in both directions.
* The obstacle: a subtree occurrence can straddle head constants and tree-variable copies,
  and it can appear in another position in an inspected form. So the substitution does not
  obviously commute with pattern instantiation. I believe the lemma holds, but I have no
  complete proof. Formalizing it would be a substantial piece of work of its own, with no
  counterpart in the paper.

## 2. Hardness (Proposition 7): the soundness direction is only sketched

The construction is a reduction from 3SAT: one d-snake/e-snake⋆ pair per clause, plus
the two swap examples `T_S`. The direction "satisfying assignment ⇒ Γ" is fine. The
direction "Γ ⇒ satisfying assignment" (Appendix A.2.1.2) must handle *arbitrary* `Γ` and
arbitrary intermediate trees, in any order of at most three steps. Several of its steps
are informal:

* **Claim 19** is explicitly labelled "We only provide a rough sketch". It is the claim
  that `ρ₁` is exactly `snake(s₁..sₙ) ⇝ snake⋆(s⋆₁..s⋆ₙ)` with each side of swapping or
  non-swapping form.
* **Claim 18 and Claim 19 depend on each other.**
  - Claim 18 (`ρ₂` is a swap) starts from "ρ₁ cannot be applied to these examples, not
    even after applying ρ₂", which is only justified once the shape of `ρ₁` is known.
  - Claim 19 uses the shape of `ρ₂` from Claim 18.
  - I believe this can be untangled. A counting argument should show that some
    transformation must have a body of size about n/3, because each application can
    create only boundedly many of the clause-specific `e(a_{C,i}, b_{C,i})` subtrees.
    Then a transformation whose head has at most 3 nodes can grow a 3-node tree to at
    most 15 nodes in two steps. Hence for `n` large enough, only `ρ₂` acts on `T_S`.
  - Given that, `ρ₂` must be a swap. The other candidates permute the three labels
    cyclically or lose information, and the transposition of the two children is not a
    power of any other such permutation.
  - All of this needs explicit constants ("n sufficiently large"), which the paper does
    not give.
* **Observation (2′)** also needs a real proof. It is the argument that no "ρ↓/ρ↑" pair
  can explain the examples ("both can copy at most three different labels"). As written,
  it ignores that tree variables copy whole subtrees with many labels, and that repeated
  tree variables test equality of subtrees.
* **The final case analysis** ("Case bad / Case good", sequences 1–3) assumes that `ρ₁`
  is applied exactly once, at the root, and that `ρ₂` acts only on variable subtrees. It
  does not rule out:
  - `ρ₂` swapping the children of path nodes;
  - `ρ₁` matching after such swaps;
  - `ρ₁` being applied twice.

  These cases look excludable, but each needs an argument about arbitrary patterns
  under the semantics of `Problem.Transforms`.

## 3. What a complete proof would additionally need in this library

* **An FO reduction from the library's 3SAT to `wellFormed ⊓ problem` in vocabulary
  `treePairs`.** It must produce first-child/next-sibling pointers and the **binary**
  label chains of `Spec.RepNat`.
  - The clause- and variable-specific labels `a_{C,i}`, `b_{C,i}` must be distinct
    numbers written in bits. This is feasible with an ordered reduction (`≤ᶠᵒ[≤]`), for
    example one-hot bit positions laid along the order plus a leading `1`.
  - The reduction also needs padding to make `n` "sufficiently large", the fixed labels
    `a, d, e, h₁ … h₆`, and the `WF` conditions: injective pointers, no sharing, no
    leading zeros.
* **A proof that the interpretation is correct.** It must decode the output structure
  back into the trees of the paper and run both directions of the correctness argument
  above against `Problem.ExplainsIn` and `Transforms`.
* **An ∃SO definition** of "there are Γ and intermediate trees" over the bit-encoded
  structures, plus the missing normalization lemma of §1.

For scale: the library's comparable complete problems take about 1–2k lines each, with
reductions far simpler than this one. My estimate for this development is well over 10k
lines. Most of it would be new mathematics (§1, and the rigorous version of §2) rather
than transcription of the paper.

## Where progress stopped

1. I read the statement, the spec, the encoding and well-formedness conditions, and the
   paper's proof (main text and Appendix A.2).
2. I checked the reduction against the formal semantics, looking for a cheating `Γ`. I
   tried table look-up via constant heads and selection by repeated tree variables, and
   found none. I also checked the permutation argument that forces `ρ₂` to be a swap.
3. I concluded that the NP-membership part has a genuine gap for `s = 3` and the hardness
   soundness is only a sketch. I stopped before writing Lean code.
