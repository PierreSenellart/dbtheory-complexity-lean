# Report: `MainStatement` (Thm 5.15(3), generalization variant) was not fully proved

## Verdict

* I believe `MainStatement` is **true** as formalized. I found no defect in `Problem.lean` or
  `Spec.lean` that would make it false. The parts I checked in Lean behave as the paper says.
* I did **not** complete the proof, and `scripts/check.sh` fails because `main` still uses
  `sorry`. I stopped because I was stuck. The obstacle is not mathematical. What remains is
  a very large amount of encoding work for which the library has no ready-made support (see
  "What blocks the proof"). Under the categories of the task, this is closest to
  **"the library lacks something"**. Strictly, nothing *impossible* is missing; the
  infrastructure needed for this particular encoding is absent and would have to be built
  from scratch.
* The paper's hardness proof also has a **gap** (it relies on an unproved property of an
  external reduction). I **repaired** that gap with a new, self-contained reduction from
  `∀∃`-QBF, and checked it in Lean at the level of `Problem.IsYes`.

## What is proved in Lean (no `sorry`, axioms: `propext`, `Classical.choice`, `Quot.sound`)

The files `Proof/Core.lean`, `Proof/Hardness.lean` and `Proof/QbfBridge.lean` (about 1300
lines) all build. `Proof.lean` imports them; `main` itself is still `sorry`.

1. `Proof/Core.lean`: generic facts about the definitions of `Problem.lean`.
   * Every CQ has a core: `ProofCore.exists_core`. The core is taken as a minimal-cardinality
     subinstance of `I_q` that the canonical example maps into.
   * Edit-distance values of Boolean queries are nonempty.
   * If the cores of `q₁` consist of reflexive atoms and no core of `q₂` has a reflexive atom,
     then `|C₁ ⊕ ρ(C₂)| = |C₁| + |C₂|`.
   * A core fits exactly the examples that its query fits.
2. `Proof/Hardness.lean`: the mathematical core of the `Π^p_2`-hardness reduction.
   * For every `∀∃`-CNF instance `Q : QData`, the instance `Q.inst` of
     `⪯^edit-dist`-generalization-verification satisfies
     `ProofHardness.QData.isYes_iff : Problem.IsYes Q.inst ↔ Q.Holds`.
3. `Proof/QbfBridge.lean`: the link to the library's complete problem.
   * For any `qbf 2` structure `A` with an enumeration `e : A ≃ Fin n`:
     `ProofHardness.qbfPi_two_iff_isYes : (QBFPi 2) A ↔ Problem.IsYes (qdataOf e).inst`.
   * `QBFPi 2` is the library's `Π^p_2`-complete problem (`QBFPi_complete`), with junk
     structures handled by the library's own semantics.
   * So the many-one reduction itself is verified. What is missing is its expression as a
     first-order interpretation into `Spec.L` (see below).

## The gap in the paper's hardness proof, and how it was repaired

For generalizations, the full version (proof of Thm 5.17(4), the item that corresponds to
5.15(3)) reduces from a restricted version of edit-dist-bounded fitting existence. The
restriction is that positive examples have no reflexive facts and that the query is `q_max`.
Its `Σ^p_2`-hardness is justified only by this remark: "in the hardness proof for
size-bounded fitting existence given in [GLS99], the (only) positive example does not
contain any reflexive facts". The paper does not reproduce that reduction. The claim
therefore rests on an external construction that the paper does not state, so it cannot be
checked from the paper alone.

I replaced it with a direct reduction from `∀X ∃Y φ` (`φ` a CNF). It keeps the paper's
`q_max` and `R`-path gadget, and all symbols are binary or ternary:

* **Symbols.** `Σ = {T} ∪ {K_a} ∪ {D_{c,x}}`, one symbol per element `a` and per pair
  `(c, x)` of the QBF structure, plus a fresh binary `R`. Let `B = |Σ|`.
  `q = q_max` has one reflexive atom on a single variable per symbol.
* **Positive example (one).**
  * `T(t, f)`;
  * for every `a`, both choices `K_a(u_a, t)` and `K_a(u_a, f)`;
  * the clause gadget `D_{c,x}(w_c, u_x, y_x)`;
  * disjointly, an `R`-path of length `B + 1`.
  * It contains no reflexive fact.
* **Negative examples.**
  * The "Boolean template" `N_φ` with `T(1, 0)`, `K_a(0, 0)` and `K_a(1, 1)`. It contains
    `D_{c,x}(⟨a⟩, p, r)` exactly when `c` is not a clause, or `a ≠ x`, or the literal of `x`
    in `c` holds under the value of `x` determined by the block marks and by `p, r`.
  * For each `S ∈ Σ`, an example `N_S`: all reflexive facts on one element except the
    `S`-fact.
  * Every negative example gets, disjointly, an `R`-path of length `B`.
* **Candidate.** The `R`-path of length `B + 1`.

The proof has these steps:

1. Every query over the schema is a generalization of `q_max`.
2. Cores of fitting queries are reflexive-free, so `edit-dist(q_max, q'') = |q_max| + |core(q'')|`.
3. The candidate is a core (path rigidity), so its distance is `|q_max| + B + 1`.
4. A fitting query with at most `B` atoms must use every symbol, because of the `N_S`.
   * Its `R`-atoms would otherwise map into the shorter path, by a "skip an unused edge"
     argument that needs no connected components.
   * So it has exactly one atom per symbol and no `R`-atom.
   * Its `K`-atoms then read off an assignment `α` of the universal block.
   * It maps homomorphically into the intended query `G_α`.
   * `G_α` maps into `N_φ` iff the CNF is satisfiable after fixing `α`.

This proves `IsYes ↔ ∀α ∃ν φ`. It also confirms the paper's claim that generalization
verification is `Π^p_2`-hard, at the level of the concrete problem.

## What blocks the proof

The proof of `MainStatement` still needs two large constructions. The library has no support
specific to either.

### (a) Hardness: an FO reduction whose output is the `Spec` string encoding

`(PiP 2).Hard` needs an (ordered, possibly relativized) first-order interpretation. It must
map every finite ordered `qbf 2` structure to a `Spec.L` structure isomorphic to
`Spec.encoding.Univ x` for the instance `x` above, or for a renamed copy of it.

The output is a token string in which every relation symbol, variable and value is written
**in binary, one token per digit**. Each token is tagged with its block kind and place, and
the output order `lt` must be a linear order matching the exact order of `Spec.serialize`
(blocks, atoms, arguments, digits). Concretely, this needs:

* **Names.** Binary names an FO interpretation can produce, e.g. `1` followed by one-hot
  codes of elements. The arithmetic names of `QData.inst` are not FO-producible. So it also
  needs either
  * a proof that `Problem.IsYes` is invariant under a global permutation of `ℕ`, or
  * a re-parametrisation of the construction by abstract injective names.
* **Interpretation.** A tagged interpretation of dimension about 5–6. For example, a
  position in an `N_S` block is indexed by (`S`, atom, argument, digit).
  * It needs domain formulas for the conditional facts of `N_φ`.
  * It needs a lexicographic order formula.
* **Isomorphism proof.** A proof that the lex-ordered domain, read as a token list, is
  exactly `serialize x`. This is a statement about nested `flatMap`s over sorted element
  lists and about `Spec.binDigits` of the chosen names.

The library has lexicographic-walk helpers (`OrderWalk`). It has no reduction whose target
is a string encoding with binary identifiers, and no generic "string builder" connecting FO
interpretations to `List` serializations. I estimate several thousand lines for this part.

### (b) Membership: a `Σ¹₃` definition over the string encoding

`(wellFormed ⊓ problem) ∈ SigmaP 3` needs an explicit second-order sentence with
`∃∀∃` blocks over `Spec.L`. It also needs a proof that the sentence holds on
`encoding.Univ x` iff `Problem.IsYes x`, transported along isomorphisms, and that it fails
on junk structures and on the empty structure.

The paper's algorithm (the complement is in `Σ^p_2`) is clear and fits in `Σ¹₃`. Its
ingredients are:

* guessed homomorphisms for `Fits` and `Contained`;
* guessed cores, together with universally quantified endomorphisms;
* guessed variable renamings `ρ`;
* cardinality comparisons `|C ⊕ ρC''| < |C ⊕ ρ'C'|` via guessed injections;
* a universally quantified competitor `q''` of at most `2m` atoms. This size bound is the
  argument of Prop. 5.15, and its proof needs a core-replacement lemma.

The obstacle is the string encoding:

* **Number equality.** Equality of two binary-coded identifiers at different positions is
  not first-order definable over `(lt, tokens)`. It needs an SO-guessed digit alignment,
  constrained to be exactly the true alignment.
* **Argument indices.** The same applies to the alignment of argument indices between two
  atoms.
* **Link to `Problem`.** Every predicate of `Problem.lean` must be related to positions of
  `serialize x`: which block, atom, argument and number a position belongs to.

The library's SO tooling works over relational vocabularies. Its existing membership
proofs (QBF, CQ evaluation, Knapsack) never decode identifiers written along a string. I
estimate this part at more than 5,000 lines.

### Why I stopped

Together, (a) and (b) are of the order of 10,000–15,000 further lines of first- and
second-order formula engineering and their semantic proofs. I could not complete that
reliably in this session.

## Pointers for continuing

* Reuse `ProofHardness.qbfPi_two_iff_isYes` as the correctness core of the reduction. The
  remaining hardness obligation is "the interpretation's output is isomorphic to
  `encoding.Univ (σ • (qdataOf e).inst)`", with `σ` renaming to FO-producible binary names.
  Proving `IsYes` invariant under `Equiv.Perm ℕ` makes the renaming free.
* For membership, first build a reusable layer over `encoding.Univ x`:
  * the SO-guessed digit alignment and its uniqueness;
  * position-to-component lemmas for `serialize`.

  Then write the `Σ¹₃` kernel against that layer.
* `ProofCore.exists_core` and the edit-distance lemmas in `Proof/Core.lean` are also needed
  for the size bound in the membership proof.
