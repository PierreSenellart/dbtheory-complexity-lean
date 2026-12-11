# Notes on `Problem.lean`

The problem is the one in Proposition 17, case 2, of the published paper (Proposition 16 in
the full version): *given a finite metric (M, δ), an inconsistent database D and a threshold
τ, does a (δ ≤ τ)-repair exist?* The signature is restricted to A = (A₁, A₂) and the
constraint to Γ_{A₁ ⊑ A₂}.

## Where each definition comes from

| Lean | Paper |
|---|---|
| `Attr` (`A1`, `A2`) | The signature A = (A₁, A₂) of case 2 (§2.2, "signature"). |
| `Instance` | The input (M, δ), D, τ (Prop. 17; §2.5 "Computational Problem"; §4.2). Γ is not stored because case 2 fixes it (see below). |
| `Instance.δ`, `Instance.IsFiniteMetric` | Metric space (§2.1): positivity (δ ≥ 0, δ(x,y)=0 iff x=y), symmetry, triangle inequality, on the finite point set M. |
| `IsOver` | "D is a database over a domain M" (Vals(D) ⊆ M, §2.2). |
| `countAt` | \|D[A]⁻¹(v)\| (§2.2), the entries of the coincidence profile p_D(v) (§2.3). |
| `InclusionConstraint` | Γ_{A_ℓ ⊑ A_j}(v) = {(i₁,…,i_q) \| i_ℓ = 0 or i_j > 0} (§2.3), with ℓ = 1, j = 2, q = 2. |
| `Satisfies` | D ⊨ Γ: p_D(v) ∈ Γ(v) for every v ∈ M (§2.3). |
| `Instance.IsBoundedRepair` | Repair (§2.4: Cells(E) = Cells(D) and E ⊨ Γ, with E a database over M) plus the bound of a (δ ≤ τ)-repair (§4.2: δ(D(c), E(c)) ≤ τ for every cell c). |
| `IsYes` | "a (δ ≤ τ)-repair exists", together with the input conditions (see below). |
| `size` | Standard encoding length (see below). |

## Modeling choices

* **Fixed constraint and signature.** Case 2 fixes A = (A₁, A₂) and Γ = Γ_{A₁ ⊑ A₂} (the
  same set on every point, i.e. uniform). Since these are the same for every instance of the
  restricted problem, Γ is hard-coded in `Satisfies` rather than given as input data.
* **Bound without weights.** The published paper (§4.2) defines a (δ ≤ τ)-repair by
  δ(D(c), E(c)) ≤ τ; the full version writes δ(D(c), E(c)) ≤ w(λ(c))·τ. We follow the
  published definition, which is the one attached to Proposition 17. The weight function w
  only enters the cost κ, which plays no role in the existence question, so no weights are
  part of the instance. (In the full version's construction for case 2, w(A₁) = w(A₂) = 1, so
  the two definitions agree there.)
* **Points.** M is represented as {0, …, numPoints − 1}; the paper's values are abstract
  elements of Vals, and only their identity matters.
* **Distances and τ are rationals.** The paper takes δ real-valued and τ > 0 real. An
  instance must be finite data, so distances and τ are given as rational numbers. The metric
  is given explicitly as a full `numPoints × numPoints` distance matrix (list of rows), the
  usual explicit representation of a finite metric (§2.1 remarks that it can be seen as a
  complete weighted graph).
* **Cells.** Cells(D) is a finite set of cells with labels; the database is a list whose
  positions are the cells, each with its label and value. A repair E is a list of the same
  length whose i-th entry is the i-th cell, required (via `List.Forall₂`) to carry the same
  label, a value in M, and a value within distance τ of the original one.
* **Input conditions moved into `IsYes`.** The paper's inputs are restricted to: a finite
  metric (matrix of the right shape satisfying the metric axioms), a threshold τ > 0, a
  database over M (all values are point indices < numPoints), and an *inconsistent* database
  (D ⊭ Γ). `Instance` carries data only; an input violating any of these conditions is a
  no-instance.
* **Range of Γ-satisfaction.** As in the paper, D ⊨ Γ quantifies over v ∈ M only (here all
  v < numPoints); for repairs this is all values, since E's values lie in M.
* **Size.** Each natural number `n` counts `Nat.size n + 1` bits (binary length, at least
  one bit); a rational counts one sign bit plus the binary lengths of its numerator's
  absolute value and its denominator. The size is the binary length of `numPoints`, plus,
  for each row of the matrix, one unit plus the sizes of its entries, plus, for each cell,
  one unit for the label plus the binary length of its value, plus the size of τ.
