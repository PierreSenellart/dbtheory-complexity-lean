# Notes on Problem.lean

Problem formalized: Proposition 17, first sentence, of the published paper
(Kaminsky, Kimelfeld, Livshits, Naumann, Wajc, *Repairing Databases over Metric
Spaces with Coincidence Constraints*, ICDT 2025): deciding whether any
(δ ≤ τ)-repair exists, given a finite metric (M, δ), a coincidence constraint Γ,
an inconsistent database D, and a threshold τ.

## Correspondence between definitions

| Lean | Paper |
|---|---|
| `Instance.numAttrs` | the signature A = (A₁, …, A_q) (Sec. 2.2), represented by q; attribute A_{j+1} is index `j` |
| `Instance.numPoints`, `Instance.dist`, `δ` | the finite metric space (M, δ) (Sec. 2.1), M = {0, …, n−1}, δ as a distance matrix |
| `IsMetric` | the metric axioms of Sec. 2.1: δ ≥ 0, δ(x,y) = 0 iff x = y, symmetry, triangle inequality |
| `Instance.constraint`, `Γ` | coincidence constraint Γ over M (Sec. 2.3): Γ(v) ⊆ ℕ^q for each v ∈ M; the input is a "finite coincidence constraint" (Sec. 2.5) |
| `Database`, `Instance.cells` | a database D : Cells(D) → Vals together with the labelling λ (Sec. 2.2); a cell is a pair (label, value), identified by its position in the list |
| `profile` | the coincidence profile p_D(v) = (\|D[A₁]⁻¹(v)\|, …, \|D[A_q]⁻¹(v)\|) (Sec. 2.3) |
| `Satisfies` | D ⊨ Γ: p_D(v) ∈ Γ(v) for all v ∈ M (Sec. 2.3) |
| `IsBoundedRepair` | a repair E of D (Sec. 2.4: Cells(E) = Cells(D), E a database over M, E ⊨ Γ) that is a (δ ≤ τ)-repair (Sec. 4.2: δ(D(c), E(c)) ≤ τ for all c ∈ Cells(D)) |
| `IsYes` | "a (δ ≤ τ)-repair exists", for an inconsistent D and τ > 0 (Sec. 4.2, Prop. 17) |
| `WellFormed` | the shapes implicit in the input: δ is a function on M × M, Γ maps every v ∈ M to profiles of length q, D is an instance of A over M |
| `size` | standard encoding length (see below) |

## Modeling choices

1. **Signature as part of the instance.** The paper fixes the signature A
   (Sec. 2.2, 2.5) and the proposition lists as inputs only (M, δ), Γ, D, τ.
   Since the required `Instance` is a single type without parameters, the
   signature length q is a field of the instance. Attributes are abstract
   names, so only q matters. For any fixed q, the problem of the paper is the
   restriction of this one to instances with `numAttrs = q`.
2. **The metric.** M is the set of points {0, …, n−1} (values are abstract in the
   paper; only the given domain M matters). The paper says the metric is given
   explicitly (Sec. 2.6, "e.g., as a graph"; Sec. 2.1 says that a finite metric
   is the shortest-path metric of the complete graph weighted by δ). We give δ as
   its n × n distance matrix. The paper allows real distances; an instance can
   only hold finite data, so distances are rational. The metric axioms are not
   built into the type: an instance whose matrix is not a metric is a
   no-instance (`IsMetric` in `IsYes`).
3. **The coincidence constraint.** Γ is given explicitly: for each point v, a
   finite list of allowed profiles (lists of q naturals). This is the "finite
   coincidence constraint Γ over M" of Sec. 2.5. A uniform Γ is also listed once
   per point.
4. **The database.** D is a list of (attribute index, point) pairs; cells are
   identified by their position in the list, so a database E with
   Cells(E) = Cells(D) is a list of the same length with the same labels at the
   same positions (`List.Forall₂` in `IsBoundedRepair`). E must be a database
   over M (values < n).
5. **The threshold.** τ is rational (same reason as the distances). The paper
   defines (δ ≤ τ)-repairs "for a threshold τ > 0"; τ ≤ 0 makes the instance a
   no-instance.
6. **Input restrictions as conditions of `IsYes`.** The following restrictions
   of the paper's inputs are not built into `Instance` but are conjuncts of
   `IsYes`, so an input that violates one is a no-instance:
   well-formedness (`WellFormed`: matrix of size n × n, one Γ-entry per point,
   profiles of length q, labels < q and values < n), the metric axioms
   (`IsMetric`), τ > 0, and the inconsistency of D (`¬ Satisfies I I.cells`;
   the proposition is stated for an inconsistent database D, Sec. 2.4).
7. **Weights.** The cost weights w : Atts(A) → ℝ≥0 of Sec. 2.4 enter only the
   cost κ, which plays no role in the existence question; they are therefore not
   part of the instance. **Difference with the full version:** the full version
   (Sec. 4.2 there, Proposition 16 there) defines a (δ ≤ τ)-repair by
   δ(D(c), E(c)) ≤ w(λ(c)) · τ, i.e. with weight-scaled thresholds, whereas the
   published paper (Sec. 4.2) uses δ(D(c), E(c)) ≤ τ. Following the instructions,
   the published definition is formalized. (The full version's reductions use
   weights equal to 1, where the two definitions agree.)
8. **Size.** Every natural number counts the length of its binary
   representation (`Nat.size`, at least 1 bit); a rational counts a sign bit plus
   the binary lengths of its numerator and denominator; each list element and
   each list adds 1 (delimiters), so that, for example, the n² entries of the
   matrix, the q entries of every profile, and empty Γ(v) are all counted. The
   paper gives no number in unary.
