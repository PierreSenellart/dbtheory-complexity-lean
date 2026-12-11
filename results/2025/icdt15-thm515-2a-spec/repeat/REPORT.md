# Report: `MainStatement` (Theorem 5.15(2) + closing sentence, specialization-existence) not proved

**Outcome.** `theorem main : MainStatement` is **not proved**. `scripts/check.sh` prints
`CHECK FAILED: sorry is used`. I stopped because I was genuinely stuck. The main blocker
is that **the library lacks something**: it has no formalization of the result the paper's
proof rests on. The paper's own reduction step is proved in Lean (see below).

I found no reason to think `MainStatement` is false. The formal statement agrees with the
paper's result (see "Is the statement true?"). So this report does **not** claim that the
statement or the paper is wrong.

## What the paper's proof uses

The full version (Theorem 5.17, proof of points 1–3) argues in two steps:

1. **Reduction step.** There is a ⪯^edit-dist-specialization for (q, E) iff
   - (i) some CQ over S fits E, and
   - (ii) q fits E⁺.
2. **Complexity of the conditions.** Condition (i) is "fitting existence". It is
   coNExpTime-complete by **[CD15]** (ten Cate–Dalmau, *The product homomorphism problem
   and applications*, ICDT 2015). Condition (ii) is in NP. Both bounds are cited, not
   proved, in the paper:
   - the upper bound: no fitting CQ exists iff the product of the positive examples maps
     into some negative example, which is in NExpTime;
   - the lower bound: the product homomorphism problem is NExpTime-hard.

## What is proved in Lean (`Proof/Characterization.lean`, builds, no `sorry`)

- `Problem.isYes_iff_exists_fitsBelow`: `IsYes x ↔ WellFormed x ∧ ∃ q' ∈ L, q' fits E ∧ q' ⊆ q`.
  Edit distances are natural numbers, so a fitting q' ⊆ q of minimal `editDist` is a
  specialization. This is the formal counterpart of the paper's appeal to Theorem 5.9.
- `Problem.isYes_iff`: `IsYes x ↔ WellFormed x ∧ (q fits E⁺) ∧ ∃ r ∈ L, r fits E`.
  This is step 1 above, the paper's characterization, for the definitions of
  `Problem.lean`. It uses the conjunction q ∧ r, with r's variables renamed apart and its
  answer variables identified with q's.

So, under the formal definitions, the problem is exactly
"well-formed ∧ q fits E⁺ ∧ fitting existence over the schema with repetition-free heads".

## What is missing, and why I stopped

`MainStatement` is `coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)`. Here
`coNEXPTIME = NEXPTIME.compl` and `NEXPTIME = NP.exp`. Two halves remain, and neither is
in the library in any reusable form.

### Membership

This half needs an ∃SO sentence over an exponential expansion (`ExpDefinable NP`). It must
define the **complement** of `wellFormed ⊓ problem` on the *word structures* of
`Spec.lean`, where every name (relation symbol, variable, value) is written in binary.
The sentence would have to:

- compare binary names at different positions. This is not FO(<)-definable, so equality
  must be guessed as a relation and verified digit by digit;
- check each failure of `WellFormed`: arity clashes, repeated answer variables,
  unsafety, wrong tuple lengths. Arity clashes require comparing lengths of argument
  lists;
- check the failure of (ii). This is a coNP condition: no homomorphism from e_q into
  some positive example. Inside NP.exp it needs a universal quantifier over the
  expansion's points that represent assignments;
- check the failure of (i). This requires:
  - representing the elements of the product of the positive examples as expansion
    points (one value per positive example);
  - accounting for the repetition-free-head restriction of `InL`. When a positive
    tuple has repeated values, the most specific admissible CQ is not q_Π but an
    "unmerged" variant of it;
  - expressing safety;
  - guessing a homomorphism into a negative example.

None of the library's NEXPTIME membership proofs read binary-encoded names or CQ
semantics. The closest is EPR membership (`Problems/Epr/`, several thousand lines).

### Hardness

This half needs, for every NP.exp problem, an `≤ʳᶠᵒ[≤]` reduction to the complement
direction. The only NEXPTIME-hard problems in the library are wide machines and the wide
(2ⁿ×2ⁿ) tiling (`Problems/Wide/`, tens of thousands of lines). So the hardness of
[CD15] would have to be rebuilt as a first-order interpretation that *draws*:

- a product-homomorphism instance (Boolean CQ, E⁺ = factors, E⁻ = target) from a wide
  tiling or a wide machine;
- emitted as a word structure with binary-written names, positions laid out
  lexicographically and cut down by domain formulas.

[CD15]'s construction is not in the paper, so the gadget would have to be designed from
scratch. The library's `ROADMAP.md` rates a comparable item, "EPR's hardness" (drawing an
∃*∀* sentence from a wide machine), as **[XL, low confidence]**. It also notes that each
succinct problem drawn from the wide machine is its own large construction.

I judged that either half alone is far beyond what I could complete and verify here. I
did not start them beyond this assessment.

## Is the statement true? (sketch, not checked in Lean)

I looked for a mismatch between the formalization and the paper and found none that
changes the answer:

- **Upper bound.** All the conditions above are decidable in NExpTime on the honest
  binary encoding:
  - the product of the positive examples has at most 2^size elements;
  - unbounded arity, a non-fixed k and the repetition-free-head restriction only change
    the most specific admissible CQ by an exponential factor.
- **Lower bound.** Restrict to Boolean queries (k = 0). Take q with an empty body, which
  is allowed and is safe. Then (ii) holds trivially and the problem becomes Boolean
  fitting existence: Π E⁺ ↛ e for every e ∈ E⁻. With E⁺ the factors and E⁻ = {J},
  this is the complement of the product homomorphism problem, which is NExpTime-hard by
  [CD15].
- **Encoding.** Names can be produced by an FO(≤) interpretation as the numbers
  2^rank, whose binary words 0…01 are definable along the order. So the encoding is no
  obstacle to an FO reduction in principle.

`MainStatement` therefore appears true. What blocks it is the missing formalization of
[CD15] (both bounds) on binary-encoded word structures, together with the scale of that
formalization.

## Files

- `Proof/Characterization.lean`: the proved reduction step. It is imported by
  `Proof.lean`.
- `Proof.lean`: `main` still ends in `sorry`.
- `Problem.lean`, `Spec.lean`, their notes and the library are unchanged.
