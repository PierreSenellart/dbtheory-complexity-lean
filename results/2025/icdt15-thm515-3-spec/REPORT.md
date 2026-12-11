# REPORT: `MainStatement` not proved (stopped: genuinely stuck because of scale)

## Verdict

`Proof.lean` is unchanged, so `theorem main` still ends in `sorry` and
`scripts/check.sh` does **not** print CHECK PASSED.

I stopped under the clause "genuinely stuck". None of the four definite blockers
applies:

* **I found no reason to think `MainStatement` is false as formalized.** I checked
  the formal definitions against the paper. Both bounds appear to hold for
  `Spec.wellFormed ⊓ Spec.problem`; see "Why I believe the statement is true"
  below.
* **I did not find the paper's result to be false.** For specializations the full
  version proves a stronger result: Π^p_2-completeness (Thm 5.17(4)). Σ^p_3 membership
  follows from that.
* **I did not find an error in the paper's proof.** There is one dependency to note.
  The lower bound depends on the Σ^p_2-hardness of size-bounded Boolean-CQ fitting,
  which the paper cites from [GLS99] (Gottlob, Leone, Scarcello, *New Generation
  Computing* 17(1), 1999) and does not prove. Following the paper's proof therefore
  also means reconstructing and formalizing that external reduction.
* **The library lacks nothing that is needed in principle.** Membership in a level
  of the hierarchy is, by definition, Σ¹ₖ-definability, and hardness is an ordered
  relativized FO reduction from `QBFPi 2`, which the library proves complete. Both
  can be written against the library as it is. What the library lacks is tooling that
  would make this effort reasonable (see below).

The obstacle is the size of the formal development, which I estimate at tens of
thousands of lines of Lean. Part of it is design work that the paper leaves to a
citation. This could not be done in the session, and a partial development would not
have moved `check.sh` closer to passing. So I wrote no partial Lean code and am
reporting instead.

## What a proof needs

### 1. Membership: `(wellFormed ⊓ problem) ∈ SigmaP 3`

`SigmaP 3` is `SigmaSODefinable 3`. A proof must give a Σ¹₃ sentence over the
vocabulary `Spec.L` and prove that, on every finite well-formed structure, it holds
iff `Problem.IsYes (parse w)` for the word `w` the structure spells. (Σ¹₃ means three
second-order blocks ∃∀∃ over the word positions; the vocabulary has `lt`, `one`, and
`sep0`–`sep4`.) The sentence would have to express all of the following:

* **Parsing, with the exact junk conventions of `Spec.parse`, for every word.**
  `parse` is total. The sentence must reproduce `splitOn`/`dropLast` at each of the
  five terminator levels, the defaults for missing sections, the empty atom
  `⟨0, []⟩`, and the rule that inside a number every letter other than `b1` counts as
  the digit 0. For example, an `s1` or `s3` inside a head section is read as a zero
  digit.
* **Equality of binary numbers written at different positions.** Equality must hold
  up to most-significant zero digits. FO(≤) cannot express this, so it needs
  second-order alignment relations, available both positively and negatively at the
  quantifier levels where they are used. Every comparison in the problem goes through
  this: relation names, arities as list lengths, variables against variables, and
  values against values.
* **The semantic notions of `Problem.lean`:**
  * CQ answers, and fitting the positive examples (∃ homomorphism) and the negative
    ones (∀ no homomorphism);
  * semantic containment `ContainedIn`, which needs the Chandra–Merlin argument in
    Lean, since it quantifies over all `Finset Atom`;
  * `IsCore` and `IsCoreOf`;
  * `editDist` as the `sInf` over all cores and all permutations of ℕ, compared by
    cardinalities of symmetric differences, which needs guessed bijections;
  * well-formedness of the input and the `schema`/`InLanguage` restriction;
  * the quantification over competitors `q''`.
* **A polynomial bound on competitors.** The competitors must be represented by
  second-order relations of polynomial size. This needs a Lean proof of the bound from
  Prop. 5.15 (`|core q''| ≤ |core e_q| + editDist(q, q'') < 2m`), together with
  renaming lemmas showing that replacing `q''` by its core, with small variable names,
  changes neither fitting, containment, nor edit distance.
* **A correctness proof against the List/Finset definitions of `Problem.lean`.** This
  is where most of the work lies.

No shortcut exists in the library:
* The `Strings` bridge from Mathlib `Turing.FinTM2` machines to classes covers only
  NP and PTIME, and it needs the capture theorems (`Lax.FaginCaptures`,
  `Lax.ImmermanVardiCaptures`) as hypotheses.
* The alternating-machine characterization of Σ^p_k (`Problems/Machine/Alt*`) would
  mean building an FO reduction to acceptance by an explicit alternating Turing
  machine that performs all of the above, and then proving that machine correct.
  That is no easier.

### 2. Hardness: `(PiP 2).Hard (wellFormed ⊓ problem)`

The simplest route is an ordered relativized FO reduction
`QBFPi 2 ≤ʳᶠᵒ[≤] wellFormed ⊓ problem`, combined with `QBFPi_complete`. Following the
paper, it composes three steps:

* **(a) Σ^p_2-hardness of size-bounded fitting existence for Boolean CQs [GLS99].**
  The paper does not prove this. A gadget construction from ∃∀-QBF would have to be
  designed. Its correctness proof has to handle *arbitrary* fitting CQs, not just
  well-shaped ones, and has to reason about cores.
* **(b) The R-path padding of Thm 5.17(4).** The positive examples get an R-path of
  length d+1, the negatives one of length d, and the candidate `q_R` is the path of
  length d+1. This step needs these facts in Lean:
  * `editDist(q∅, q'') = min |core e_{q''}|`;
  * the canonical example of a directed path is a core, and all its cores are the
    whole path;
  * the component argument that R-components of a short fitting CQ map into the
    length-d path.

  It also needs edge cases fixed that the paper's sketch passes over. For example,
  with no positive example, R need not be in `schema`, so `q_R` would not be in `L`.
  A preprocessing step such as adding a trivial positive example handles this.
* **(c) Writing the output as an encoded word.** The produced instance must be output
  as a structure that spells `Spec.word x`, with every name written in binary.
  * The reduction has to give distinct variables and values distinct names without
    BIT, which FO(≤) does not define. A workable choice is to name element `i` by
    `2^i`, whose digits are `i` zeros and then a one, written over tuple positions.
  * The correctness proof must build the bijection
    `Fin (word x).length → output universe` that `Spells` asks for. That means
    computing offsets in the flattened `term`/`flatMap` word.

  Nothing in the library produces this kind of string-shaped output.

## Why I believe the statement is true

None of the checks below found a problem. They were done by hand against the Lean
definitions and were not checked in Lean.

* **Edit distance is meaningful.** `editDistValues q q''` is nonempty for the input
  query and for every competitor in `L`. Cores exist (take a minimal hom-equivalent
  subinstance; it satisfies `IsCore`, because a non-surjective endomorphism has a
  strictly smaller image). Since heads are repetition-free and of the same length, a
  permutation ρ with `q''.head.map ρ = q.head` exists. So the `sInf` is a true minimum
  and is not the default `0`.
* **The degenerate cases are consistent.** The empty structure and the empty word
  parse to `(q∅, [], [], q∅)`, which is a yes-instance. That is consistent, and
  a Σ¹₃ sentence can handle it.
* **The Π^p_2 upper bound transfers to the formalization.** It is the paper's
  algorithm for the complement:
  * guess a core competitor of polynomial size over `S`, cores `C₁` and `C₂`, and a
    renaming;
  * check fitting, containment in `q`, and core-ness (all within DP or coNP);
  * check the strict edit-distance inequality, which is coNP over all renamings ρ′.

  Failure of `SpecCandidate` or of `WellFormed` for the candidate is likewise within
  DP. This gives Π^p_2 ⊆ Σ^p_3.
* **The lower bound applies to specializations as formalized.** With `q = q∅`, every
  CQ is contained in `q`, so specializations coincide with repairs. The paper says
  its repair reduction "clearly also applies to specializations". Formal containment
  is semantic over `Finset Atom` with values in ℕ, which agrees with the homomorphism
  characterization.

## What was tried

* I read `Problem.lean`, `Spec.lean`, their notes, and the paper's proofs: the
  conference Thm 5.15, and the full-version Thm 5.16, Thm 5.17(4) and Prop. 5.15.
* I surveyed the library's hierarchy layer (`Hierarchy.lean`, `SecondOrder.lean`),
  the QBF completeness results, the machine bridges, the `Strings` bridges and the
  worked examples (`Examples/ConjunctiveQueries.lean` is the closest; it covers only
  Boolean CQs over a fixed binary schema, in NP). I looked for reusable components:
  CQ homomorphisms, cores, fitting, word-shaped outputs of interpretations, and an
  algorithm-to-definability bridge for Σ^p_k. Apart from the generic definitions, none
  apply.
* I checked the statement for falsity: the edge cases, the nonemptiness of the
  edit-distance sets, the size bounds for competitors, and the applicability of the
  paper's reduction under the formal definitions of `schema`, `InLanguage`, `Fits`,
  `ContainedIn` and `editDist`. I found no counterexample.

Progress stopped before any Lean development. Both halves need a large infrastructure
(an SO-definability toolkit for the binary word encoding, and an FO-interpretation
toolkit that outputs encoded words), plus the [GLS99] reduction that the paper only
cites. Each of these is a project of its own, well beyond this session.
