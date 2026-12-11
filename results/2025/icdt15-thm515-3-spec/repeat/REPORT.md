# REPORT: `MainStatement` not proved. Stopped because the proof is too large, not because it is wrong

**Outcome.** I did not complete `Proof.lean`, and `scripts/check.sh` does not pass.
This is the "genuinely stuck" case. I found **no** reason to think that `MainStatement`
is false, that the paper's result is false, or that the paper's proof has a gap I
could not repair. I also found nothing that is *logically* missing from the library.
I stopped because of the size of the formalization the statement requires. I judged
that size after reading the paper, `Problem.lean`, `Spec.lean`, and the relevant parts
of the library. I did not write any Lean proof code. So this report gives an
assessment and a plan, not the record of a failed formal attempt.

## Why I believe the statement is true as formalized

These are sketches, not checked in Lean.

* **Σᵖ₃ membership.** The full version (Thm 5.17(4)) proves a Πᵖ₂ upper bound, and
  Πᵖ₂ ⊆ Σᵖ₃. I checked that the paper's argument survives the formalization's
  choices:
  * A closer competitor `q''` can be replaced by the CQ with the same head whose body
    is a core of `e_{q''}`. That CQ is still safe, because the homomorphism into the
    core fixes the head variables. It is still in `L`, still fits `E`, is still
    contained in `q`, and has the same `editDist`. The last point holds because every
    core of a core `C` is `C` itself, and all cores are isomorphic over the head.
  * By the argument of Prop. 5.15, that core has at most `|core(e_q)| + editDist(q,q')`
    ≤ 2m atoms, where m is the number of atoms of `q` plus those of `q'`. Its arities
    come from the input schema. So it has a polynomial-size encoding by relations over
    the positions of the word.
  * Containment is semantic in `Problem.lean`. It coincides with the Chandra–Merlin
    test, which is an NP check.
  * The arity of `q` is part of the input here, not a constant. The paper's
    verification upper bound does not use a constant arity.
* **Πᵖ₂-hardness.** The paper reduces from the complement of edit-dist-bounded fitting
  existence: add an R-path of length d+1 to the positive examples and of length d to
  the negative ones, and take the R-path query `q_R` as the candidate. This works
  unchanged in the formalization:
  * every Boolean CQ is `ContainedIn` the empty Boolean CQ `q∅`, so every competitor
    meets the containment condition;
  * `R` occurs in the examples, so it is in the schema `S`;
  * `editDist(q∅, q'') = |core(e_{q''})|`;
  * `q_R` is a core, at distance d+1.

  Hardness is cofinal under `≤ʳᶠᵒ[≤]`, which may use a linear order on the input. So
  an output that is a word with binary names can, in principle, be produced by a
  first-order interpretation. For example, give an element of rank r the name 2^r:
  its digits are r zeros followed by a one, written over the positions below it.

## Why I stopped

`MainStatement` needs two separate developments, both much larger than anything of
this kind in the library. For calibration, the library's Knapsack (NP-complete, binary
weights, a vocabulary designed for the problem) takes about 1,700 lines across its
files, and QBF about 1,600.

### 1. Membership: `wellFormed ⊓ problem ∈ SigmaP 3`

The obligation is an explicit Σ¹₃ sentence over `Spec.L`, together with a proof that
on every finite nonempty structure it holds exactly when the structure spells a word
`w` with `Problem.IsYes (parse w)`. That needs:

* **Parsing inside the logic, junk words included.** `wellFormed` only asks for a
  linear order and at most one letter per position, so the sentence must follow
  `parse` on *every* word:
  * splitting on five levels of terminators, with `splitOn`/`dropLast` behaviour;
  * the defaults for missing parts (`getD`), and parts beyond the expected number
    being ignored;
  * an atom with no number reading as `⟨0, []⟩`;
  * every letter other than `b1` reading as the digit 0.
* **Equality of names written in binary.** Digits are least significant first, and
  trailing zeros are allowed, so `1` and `10` (written `b1`, `b1 b0`) name the same
  number. Comparing two names needs a guessed digit alignment, or an LFP/Horn
  subformula. Name equality is used everywhere: atoms against facts, variables within
  a query, relation names across the whole input for arity consistency.
* **List-length comparisons.** Head lengths and tuple lengths must be compared, by
  guessed bijections.
* **The semantic layers.**
  * homomorphisms into examples, guessed as relations on positions;
  * universally quantified non-homomorphism into the negative examples;
  * Chandra–Merlin, proved in Lean against the semantic `ContainedIn`;
  * cores, through universally quantified endomorphisms;
  * `editDist` as an `sInf` over cores and permutations of ℕ, with comparisons of
    cardinalities of symmetric differences, needing guessed injections;
  * a universally quantified competitor `q''` encoded over pairs of positions, with
    the size bound above proved in Lean. This includes the theory of cores: they
    exist, they are unique up to isomorphism over the head, and the core of a core is
    itself.
* **The correctness proof** of all of this against the `List`-level definitions of
  `Spec.lean` and `Problem.lean`.

The library has no infrastructure for word-encoded structures. Nothing outside
`Spec.lean` uses `Spells` or `splitOn`. Its bridge from computation to logic
(`Strings`) covers only NP and PTIME, and depends on capture theorems taken as
hypotheses, so it cannot shortcut a Σᵖ₃ upper bound. The alternative of an FO
reduction to alternating-machine acceptance would mean programming and verifying an
alternating Turing machine for this problem, which is no smaller.

### 2. Hardness: `(PiP 2).Hard (wellFormed ⊓ problem)`

The paper's proof rests on the Σᵖ₂-hardness of size-bounded CQ fitting existence,
which it cites from Gottlob–Leone–Scarcello 1999 [GLS99] and does not prove. Following
it in Lean means:

* **GLS99.** Formalize the GLS99 reduction from ∃∀-QBF, or design and prove a direct
  one from the library's `QBF∀ 2`. Its correctness argument concerns *arbitrary*
  fitting CQs and their cores.
* **The paper's reduction and its correctness.** This includes the
  connected-component argument that R-components of a fitting query with at most d
  atoms map into the shorter path, and that `editDist(q∅, ·)` is the core size under
  the formal `sInf` definition.
* **The word as an interpretation.** Express the instance as a relativized ordered FO
  interpretation that outputs the *word*: a linear order on tuple positions, letter
  predicates, and binary names laid out digit by digit. Then prove that the output
  structure `Spells` a concrete word whose `parse` is the intended instance. That
  means relating the lexicographic order on tuples to list indices in a nested
  `term`/`flatMap` word.

### Estimate

From the calibration above and the list of components, I estimate the full proof at
well over 15,000 lines of new Lean, likely several times that. A large share of it is
the parsing and word-spelling layers, which exist only because of the word encoding
chosen in `Spec.lean`. I judged that this could not be completed reliably within this
task, so I stopped instead of leaving a partial proof with `sorry`. That is not
allowed, and it would not pass the check anyway.

## Classification

None of the three "false or broken" verdicts applies, as far as I can tell:

* **"`MainStatement` false as formalized":** no counterexample found; the sanity
  checks above suggest it is true.
* **"The paper's result is false":** no evidence for this.
* **"The paper's proof has a gap":** the proof is sound modulo the cited GLS99 result.

The closest category is **"genuinely stuck"**, because of scale. The library does
contain the needed definitions (`SigmaP`, `PiP`, `CofinalHard`, the Π₂-complete
`QBF∀ 2`). What it lacks is the supporting infrastructure that would make this
tractable:

* Σ¹ₖ definability over word or string encodings with binary numbers;
* the theory of CQ cores and homomorphisms;
* the GLS99 hardness result.
