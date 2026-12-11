# REPORT: `MainStatement` cannot be proved

## Verdict

The obstacle is the **paper's result itself**. The paper's authors retract the claim in the full
version. It does not hold unless NP = coNP, so its proof cannot be repaired either.

`MainStatement` follows the conference claim faithfully. That claim is that
⪯^edit-dist-specialization-existence is coNP-complete when the number of examples is bounded.
The membership half, `∀ q, {i | IsYes q i} ∈ coNP Spec.enc`, would imply NP ⊆ coNP, which is
open. So `main` cannot be proved without settling NP vs coNP. `Proof.lean` is unchanged and still
contains `sorry`, so `scripts/check.sh` does not pass.

## The authors' own correction

In the full version (`paper/full-version.txt`), the result is Theorem 5.17, at lines 1384–1402.
Its closing sentence says:

> Item 2 also holds for generalizations, while for specializations we only have a DP upper bound.

Footnote 5 (lines 1400–1402) adds:

> In the conference version of this paper, it was incorrectly claimed that […] the DP upper
> bound for a bounded number of examples was incorrectly stated for generalization-existence
> instead of specialization-existence.

So the conference version claimed coNP-completeness for specialization-existence. The authors now
say this was a mix-up with generalization-existence. Their proof (lines 1436–1446) gives a
characterization: a specialization exists iff

- (i) some CQ fits E, which is coNP for a bounded number of examples, and
- (ii) `e_q → Π_{e∈E⁺} e`, which is NP-complete.

This gives only a DP upper bound.

## Why coNP membership fails unless NP ⊆ coNP

Condition (ii) makes the problem NP-hard, even with a single example.

Take arity 0, no negative examples, and a single positive example `(I, ())`. Suppose `q'` is a
specialization. Then `q'` fits `(I, ())` and `q' ⊆ q`, so `q` maps to `I`. Conversely, suppose `q`
maps to `I`. Then `q` is itself a specialization. It is a candidate, it fits, and `q ⊆ q`. It is
also `⪯`-minimal, because `edit-dist(q, q) = 0`.

So the problem with parameter `(arity 0, ≤ 1 example)` contains Boolean CQ evaluation. That
includes 3-colourability: let `q_G` be the CQ whose atoms are the edges of G in both directions,
and let `I = K₃`.

Since 3-colourability is NP-complete, coNP membership of this problem would give NP ⊆ coNP. The
first conjunct of `MainStatement` asserts coNP membership for every value of the fixed part,
including `(0, 1)`.

The hardness conjunct is not the problem. Fitting existence is coNP-hard already for a bounded
number of examples [CD15], and it reduces to specialization-existence. If NP = coNP, then DP = coNP
and `MainStatement` would most likely hold. So `MainStatement` is not refutable in Lean either. It
is equivalent, up to these standard facts, to an open problem.

## What was checked in Lean

`Evidence/NPHardness.lean` builds against `Problem.lean` with no `sorry`, using only the axioms
`propext`, `Classical.choice` and `Quot.sound`. Check it with
`lake env lean Evidence/NPHardness.lean`. It proves these results about the formalized problem
exactly as stated in `Problem.lean`:

- `Evidence.exists_coreOf`: every CQ has a core in the sense of `Problem.IsCoreOf`.
- `Evidence.editDistLE_self`: `EditDistLE q q n` holds for every `n`.
- `Evidence.isYes_iff_of_neg_nil`: if there are no negative examples, then `IsYes p x` holds iff
  `WellFormed p x` holds and `x.query` answers every positive example.
- `Evidence.isYes_threeCol_iff`: for the fixed part `⟨0, 1⟩` and the instance `threeCol edges`,
  `IsYes ⟨0,1⟩ (threeCol edges) ↔ ∃ c : ℕ → Fin 3, ∀ e ∈ edges, c e.1 ≠ c e.2`. The instance
  `threeCol edges` is the Boolean CQ of the graph, with `K₃` as its single positive example.

**Not checked in Lean (sketch):** two steps are argued only on paper.

- That the map `edges ↦ threeCol edges` is a polynomial-time reduction under `Spec.enc`. It is
  plainly a linear-size syntactic transformation.
- How NP-hardness combines with the first conjunct of `MainStatement` to give NP ⊆ coNP for the
  library's classes.

Neither step affects the conclusion. Proving `MainStatement` would require proving a
problem that is NP-hard under polynomial-time reductions to be in coNP.
