# Report: `MainStatement` is false in its Boolean cases

`Spec.lean` is complete, and `scripts/check.sh` prints `CHECK PASSED`. `MainStatement` is
stated exactly as dictated. It is, however, **false**: the family of cases includes CQs with
an empty head, and for those the counted quantity is identically `0`.

## The counterexample

Take the case `Q() ← R₀(x), R₁(x, y), R₂(y)` (`BooleanCase.case0` in
`report/BooleanCase.lean`). It is a legitimate value of `Problem.Case`:

* it has no self-joins;
* it is safe, since its head is empty;
* it is not sq-hierarchical: it is not even all-hierarchical, because
  `atoms(x) = {R₀, R₁}` and `atoms(y) = {R₁, R₂}` are neither nested nor disjoint.

`Problem.NOTES.md` (item 13) keeps such Boolean, non-hierarchical queries as cases on
purpose.

For any value `q` of the fixed part whose query has an empty head:

1. `ar(Q) = 0`, so `Q(D) ⊆ Const⁰` has at most one tuple. The bag `{{τ(t) | t ∈ Q(D)}}`
   has at most one element, so `Dup` is `0` on every database.
2. Hence every utility `ν(C)` is `0`, `Shapley(f, A)` is `0`, and `Problem.count q I = 0`
   for every instance `I`.
3. Hence `Spec.problem q` is `0` on every structure, and so is its restriction to
   `wfSentence q`.

`MainStatement` asks for some such `q` with
`SharpP.OneCallHard ((problem q).restrict (wfSentence q))`. Take any `#P` problem `D` and
any one-call reduction `f : D ≤ᶜ[≤] (that problem)`. Then, on every finite nonempty ordered
structure, `D A = f.post.eval A 0`. So under `MainStatement`, **every `#P` counting
problem would be the value of a fixed post-processing term with the oracle answer `0`**:

* polynomials in first-order (with order) definable cardinalities;
* `2^(polynomial)`;
* `+ * − / %`.

The last step, that this is impossible, uses known complexity results:

* **Conditional on P ≠ NP.** Such a term is evaluable in polynomial time, since it is a
  fixed number of arithmetic operations on numbers of polynomially many bits. #SAT would
  then be in FP, and hence P = NP (indeed P = PP).
* **Unconditionally, from the literature.** Such a term is computable in
  DLOGTIME-uniform `TC⁰`:
  * counting the tuples that satisfy an FO(≤) formula is in uniform `TC⁰`;
  * a fixed number of additions, multiplications, subtractions, divisions and remainders
    is in uniform `TC⁰` (division by Hesse, Allender and Barrington, 2002).

  The permanent of 0-1 matrices is in `#P`: the library's #Cycle Cover is a `#P` problem.
  By Allender ("The permanent requires large uniform threshold circuits", 1999), the
  permanent is not in DLOGTIME-uniform `TC⁰`.

The same degenerate case makes the paper's claim itself false for Boolean queries. There,
computing `Shapley(f, Dup ∘ τ ∘ Q)` is trivially in FP, since the answer is always `0`, so
it is not FP^#P-complete unless FP = FP^#P. The paper's proof (Appendix E, Lemma E.1)
handles non-∃-hierarchical queries by appeal to its Theorem 3.1. That theorem cannot apply
to a constant aggregate query.

A statement that avoids the problem restricts the cases to queries with a nonempty head.
For a non-Boolean safe query, different databases yield several answers, and the
degeneracy disappears. Whether that restricted statement holds is not examined here.

## What was checked in Lean

`report/BooleanCase.lean` (compile with `lake env lean report/BooleanCase.lean`) proves,
with only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `BooleanCase.count_eq_zero`: for every `q` whose query has an empty head,
  `Problem.count q I = 0` for every `I`.
* `BooleanCase.restrict_eq_zero`: `(Spec.problem q).restrict (Spec.wfSentence q) A = 0` for
  every structure `A`.
* `BooleanCase.sharpP_of_mainStatement`: under `MainStatement`, for every case `c` with an
  empty head, every `D ∈ SharpP` has a `PostTerm` `t` with `D A = t.eval A 0` on all finite
  nonempty ordered structures.
* `BooleanCase.case0`: the query `Q() ← R₀(x), R₁(x, y), R₂(y)` as a `Problem.Case`, with
  an empty head (`case0_boolean`). The hypothesis of the previous item is therefore not
  vacuous.

The final step is a **sketch**, not checked in Lean. It is the claim that no oracle-free
post-processing term computes every `#P` problem. It rests either on P ≠ NP, or
unconditionally on Allender's lower bound together with uniform `TC⁰` division. The library
has no lemma placing post-processing terms in FP, nor any circuit lower bound, from which
it could be derived.
