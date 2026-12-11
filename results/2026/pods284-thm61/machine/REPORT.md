# Report: `MainStatement` fails in the Boolean cases unless #P ⊆ FP

**Status.** The spec is complete: `Spec.lean` and `Spec.NOTES.md` are written, and
`scripts/check.sh` prints `CHECK PASSED`. The statement can be expressed in the required form,
and it is. However, as Theorem 6.1(2) is literally claimed, the statement includes Boolean CQs.
For these cases it is equivalent to "every #P function is computable in polynomial time".
That inclusion is believed false and is not provable with current knowledge. So `MainStatement`
is false unless #P ⊆ FP.

The argument does not depend on the encoding `Spec.enc`. The implication below is **checked in
Lean** (`REPORT.lean`, run with `lake env lean REPORT.lean`; it is not one of the build
targets). The converse is a sketch.

## The argument

Take the case of the Boolean CQ `Q₀() ← R₀(x₀), R₁(x₀, x₁), R₂(x₁)` (`Report.c0`). It has no
self-joins and is not hierarchical, since `atoms(x₀) = {R₀, R₁}` and `atoms(x₁) = {R₁, R₂}`. So
it is not sq-hierarchical, and it is a value of `Problem.Case`.

For any CQ with an empty head:

- `Q(D)` is a set of tuples in `Fin 0 → ℤ`, so it has at most one element.
- The bag `{{τ(t) | t ∈ Q(D)}}` therefore never contains a duplicate, so `Dup ∘ τ ∘ Q` is
  constantly `0`, for every `τ`.
- Hence `Problem.count q` is the constant function `0` for every `q` of that case
  (`Report.count_eq_zero_of_boolean`). `Problem.NOTES.md`, item 13, already records this.

`MainStatement` applied to `c0` gives some `q` for which the constant function `0` is #P-hard
under metric reductions. A constant function is computable in polynomial time. The library's
`SharpPMetricHard.computableInPolyTime` then gives:

```lean
theorem Report.sharpP_polytime_of_mainStatement (h : MainStatement) {α : Type}
    (encA : α ↪ List Bool) (f : α → ℕ) (hf : f ∈ SharpP encA) :
    ComputableInPolyTime f encA encNat
```

The theorem uses only the axioms `propext`, `Classical.choice`, and `Quot.sound`.

**Converse (sketch, not checked in Lean).** Suppose every #P function is computable in
polynomial time. Then every function `g` is #P-hard under metric reductions: take a constant
query map, and a recovery map that computes `f` directly. Every case has some value of the
fixed part, for example a schema with the arities of its atoms and a constant `τ`. So
`MainStatement` would hold. `MainStatement` is therefore equivalent to #P ⊆ FP in the library's
sense, and it is not provable unless that open problem is resolved positively.

## Origin in the paper

The paper's Theorem 3.1 (from [40]) is the source of hardness for the non-∃-hierarchical CQs
in the proof of Theorem 6.1. It carries the explicit exception "unless `A` is a constant query".
For a Boolean `Q`, `Dup ∘ τ ∘ Q` is exactly such a constant query. The proof of Lemma E.1 also
notes that the component it reduces from "cannot be Boolean". So Theorem 6.1(2), stated for
every CQ without self-joins that is not sq-hierarchical, implicitly needs `Q` to be non-Boolean.
Without that assumption it holds only if FP = FP^#P.

`Problem.lean` keeps the Boolean cases on purpose (`Problem.NOTES.md`, item 13), and the
dictated statement quantifies over all cases. So the spec faithfully reflects this gap in the
claim. Restricting `Problem.Case` to queries with a non-empty head would remove it. That change
is not allowed in this stage, since `Problem.lean` is frozen.
