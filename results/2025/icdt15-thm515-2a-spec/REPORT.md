# Report: `MainStatement` not proved

**Status: genuinely stuck because of scale. The library lacks the result the paper's
proof uses as a black box.** I do not claim that `MainStatement` is false. I believe it
is true. `scripts/check.sh` does not pass: `Proof.lean` still has `sorry` in `main`.

## What the statement requires

`MainStatement` is `coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)`. Here
`coNEXPTIME = NEXPTIME.compl` and `NEXPTIME = NP.exp` (∃SO read over an exponential
expansion). The statement has two halves.

1. **Membership.** The complement of `wellFormed ⊓ problem` must be `ExpDefinable NP` on
   the *word* structures of `Spec`. Their names (relation symbols, variables, values) are
   written as binary digit strings at positions of the word.
2. **Hardness.** For every problem `Q` with `Qᶜ ∈ NP.exp`, there must be a reduction
   `Q ≤ʳᶠᵒ[≤] wellFormed ⊓ problem`. In practice this means an ordered FO interpretation
   from the complement of a NEXPTIME-complete problem of the library (`WideTiling`,
   `WideRegAccept`, …) into these word encodings, with a correctness proof.

## What the paper's proof gives

Full version, Theorem 5.17, proof of Points 1–3. A ⪯^edit-dist-specialization for (q, E)
exists iff (i) some CQ over S fits E and (ii) q fits E⁺. The paper then says that
testing (i) "is coNExpTime-complete … [CD15]". So the whole complexity-theoretic content
of the theorem, both membership and hardness, is imported from ten Cate–Dalmau 2015: the
product homomorphism problem / fitting existence is coNExpTime-complete.

The library has nothing on this. There is no CQ fitting, no direct products of
structures, and no product homomorphism problem. The only NEXPTIME-complete problems
are wide machine acceptance and wide tiling.

## What a proof would need, and why I stopped

* **Semantics (done).** The edit-distance part of the problem is irrelevant to
  existence, because `editDist` is ℕ-valued and so has a minimum. I proved this in Lean,
  in `Proof/Semantics.lean`, theorem `Problem.isYes_iff`:
  `IsYes x ↔ x.WellFormed ∧ ∃ q', x.InL q' ∧ x.FitsBelow q'`.
  It builds with no `sorry`. Building on it, one would still need to formalize:
  * the [CDFL23] fact that the product of the positive examples is the most specific
    fitting CQ;
  * the paper's (i)+(ii) characterization, including safety: the distinguished
    elements of the product must lie in its active domain;
  * the q ∧ r construction.

  That is a substantial but feasible amount of Lean.
* **Membership (not done).** One needs an explicit `ExpExpansion` of the word vocabulary
  and an NP (∃SO) sentence over the expanded universe. The sentence must say: the input
  is not well-formed, or q does not map to some positive example, or some positive
  tuple is outside its active domain (no safe fitting CQ), or the product of the
  positive examples maps homomorphically to some negative example. This requires all of
  the following, inside the logic, on binary-encoded names:
  * equality and inequality of names. These sit at unaligned positions of the word, so
    they are not FO(≤)-definable directly and must be guessed and verified;
  * the elements of an exponential-size product: functions from the examples to their
    values;
  * the product's facts, for relations of unbounded arity.

  Each part would need a correctness proof against `Problem.Answers` and
  `Problem.Contained`. The library's own exponential developments of comparable kind
  run to thousands of lines per problem.
* **Hardness (not done).** One needs a formalized proof of [CD15]'s NEXPTIME-hardness of
  the product homomorphism problem: a reduction from 2ⁿ×2ⁿ tiling (or a wide machine)
  in which the product of polynomially many positive examples encodes the exponential
  grid, and homomorphisms to a negative example correspond to tilings. Its correctness
  would have to be proved in Lean. It would then have to be written as an *ordered FO
  interpretation* whose output is the `Spec` word encoding: a linear order of positions,
  marker letters, and binary digit strings for names (for example 1ᵏ for the k-th
  name). It would also need a proof that the interpreted word decodes to the intended
  instance. For scale: the library's proof that wide tiling is NEXPTIME-hard
  (`Problems/Wide/`) is about 99,000 lines.

Both halves are far beyond what I could complete here. Neither is a gap in the paper:
the paper legitimately cites [CD15]. The missing ingredient is a formalization of that
cited result (and of a NEXPTIME membership argument over binary-encoded words), which
the library does not provide.

## Assessment of the formal statement

I found no reason to think `MainStatement` is false as formalized:

* The reduction of the problem to "∃ q' ∈ L fitting E with q' ⊆ q" is checked in Lean
  (`Problem.isYes_iff`).
* The paper's characterization (i)+(ii) holds for the formal language `L`. If q fits E⁺
  and r over S fits E, then q ∧ r, with r's answer variables identified with q's, is
  safe and has a repetition-free head. It fits E and is contained in q. The converse is
  immediate. This step is a sketch, not checked in Lean.
* Hardness survives the formalization's restrictions, also as a sketch. With q the
  Boolean CQ with empty body (safe, trivially fitting E⁺), the problem is Boolean CQ
  fitting existence, which is the complement of the product homomorphism problem and
  coNEXPTIME-hard by [CD15].

Remark on the paper's text: the published proof contains two paragraphs both starting
"And second, there is a ⪯^edit-dist-specialization …", with different characterizations:
"q fits E⁺" in one, "e_q → Π_{e∈E⁺} e" in the other. The first is the correct one for
this formalization. Either way, the complexity claim is unaffected.

## Files

* `Proof/Semantics.lean`: `Problem.isYes_iff`, fully proved.
* `Proof.lean`: imports it. `main` is still `sorry`.
