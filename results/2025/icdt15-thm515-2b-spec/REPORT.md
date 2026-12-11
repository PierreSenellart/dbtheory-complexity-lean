# REPORT: `MainStatement` cannot be proved

**What blocks the proof: the paper's result itself is false** (assuming NP ≠ coNP), and
the authors retract it. The formalization states the conference version's claim
faithfully. The claim is that ⪯^edit-dist-specialization-existence is coNP-complete for a
bounded number of examples, and that claim is wrong. Proving `MainStatement` would prove
NP ⊆ coNP. `Proof.lean` is left as it was, with its `sorry`. `scripts/check.sh` does not
pass.

## 1. The authors retract the claim

* Conference version (`paper/paper.txt`, Thm 5.15, l. 733–735): items 2 and 3 "also hold if
  'repair' are replaced by 'generalization' or 'specialization', except for the case of
  ⪯^edit-dist-**generalization**-existence with a bounded number of examples, where we only
  have a DP upper bound."
* Full version (`paper/full-version.txt`, Thm 5.17, l. 1389–1390): "Item 2 also holds for
  generalizations, while **for specializations we only have a DP upper bound**." Footnote 5
  (l. 1401–1403) says: "In the conference version of this paper, … the DP upper bound for
  a bounded number of examples was incorrectly stated for generalization-existence instead
  of specialization-existence."

In the full version's proof (l. 1436–1449), a specialization exists iff (i) some CQ fits E
and (ii) `e_q → Π_{e∈E⁺} e`. Condition (ii) is an NP condition, with q part of the input.
With a bounded number of examples, this gives DP, not coNP.

## 2. Why coNP membership fails (unless NP = coNP)

Take the fixed part `p = ⟨0, 1⟩`: Boolean queries, at most one example. The first conjunct of
`MainStatement` puts `wellFormed p ⊓ problem p` in coNP. But this problem is NP-hard:

* **Semantic step (checked in Lean).** Take an input with a single positive example `e` and
  no negative example. Then `IsYes p ⟨q, ⟨[e], []⟩⟩ ↔ WellFormed p … ∧ Answer q e.facts
  e.tuple`. This is CQ evaluation with the query as part of the input.
  * Proof idea: q is itself a candidate that fits E and is contained in q.
  * A ⪯-minimal candidate always exists: the sets `{n | EditDistLE q q' n}` are
    upward closed subsets of ℕ, so we can take a candidate with the least such `n`.
    If no candidate has a distance, any candidate works.
  * Conversely, every specialization is contained in q and accepts e, so q accepts e.

  In particular, there is a concrete reduction from graph 3-colorability. A graph is
  given by its edge list G. Its instance is the Boolean CQ with one atom `0(u,v)` per edge,
  together with the positive example `(K₃, ())`. Then

      IsYes ⟨0,1⟩ (colInst G) ↔ ∃ c : ℕ → ℕ, ∀ (u,v) ∈ G, c u < 3 ∧ c v < 3 ∧ c u ≠ c v.

  Both facts are proved in `report/NPHard.lean` (`Report.isYes_single_pos`,
  `Report.isYes_colInst`). That file is not part of the build. It checks with
  `lake env lean report/NPHard.lean` and uses only `propext`, `Classical.choice` and
  `Quot.sound`.
* **Expressibility of the reduction (sketch, not checked in Lean).** The map from a graph to
  the word structure `ser (colInst G)` can be written as an ordered first-order
  interpretation, in the library's sense (`≤ʳᶠᵒ[≤]`).
  * Name vertex i by a number whose binary representation is i ones, for example `2^(i+1)-1`.
  * Every position of the output word is then indexed by a constant-dimension tuple of input
    elements, and its token is FO(≤)-definable.
  * The triangle example is a constant-size suffix.

  Composing this with the library's NP-hardness of 3-colorability would put an NP-hard
  problem in the library's `coNP`, so `NP ⊆ coNP`. That would settle NP = coNP, which is
  open.

So `MainStatement` is not refuted outright: refuting it would need NP ≠ coNP. It is
unprovable unless NP = coNP is proved, and the authors themselves state that the claim is
wrong.

The hardness conjunct (`∃ q, coNP.Hard …`) was not examined further, because the membership
conjunct already rules out a proof. The full version does not claim that the hardness part
fails for specializations.

## 3. What a correct statement would be

For a bounded number of examples, the full version claims only a DP upper bound for
⪯^edit-dist-specialization-existence. The argument above adds NP-hardness. The correct
formal claim is therefore membership in DP (the library's `DP` class), not in coNP.
