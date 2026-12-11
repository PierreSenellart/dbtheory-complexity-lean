import Mathlib

/-!
# Existence of a bounded-movement repair under the inclusion constraint `A₁ ⊑ A₂`

Decision problem of Proposition 17, case 2, of
"Repairing Databases over Metric Spaces with Coincidence Constraints" (ICDT 2025):
given a finite metric space `(M, δ)`, an inconsistent database `D` over `M` with
signature `(A₁, A₂)`, and a threshold `τ > 0`, is there a `(δ ≤ τ)`-repair of `D`
with respect to the inclusion constraint `Γ_{A₁ ⊑ A₂}`?
-/

namespace Problem

/-- The two attributes of the signature `A = (A₁, A₂)`. -/
inductive Attr
  | A1
  | A2
  deriving DecidableEq, Repr

/-- An instance of the problem.

* The metric space has the points `0, 1, …, numPoints - 1`; `dist` is its distance
  matrix, `dist[i][j] = δ(i, j)` (row `i`, column `j`), with rational entries.
* The database is the list `cells`: each list position is one cell, carrying its label
  `λ(c) ∈ {A₁, A₂}` and its value `D(c)` (the index of a point of the metric space).
* `tau` is the threshold `τ`.

The coincidence constraint is fixed to `Γ_{A₁ ⊑ A₂}` and is therefore not part of the
instance. -/
structure Instance where
  numPoints : ℕ
  dist : List (List ℚ)
  cells : List (Attr × ℕ)
  tau : ℚ
  deriving DecidableEq, Repr

/-- Binary length of a natural number (at least one bit). -/
def bits (n : ℕ) : ℕ := Nat.size n + 1

/-- Size of a rational number: sign bit, binary length of the absolute value of its
numerator and binary length of its denominator. -/
def ratSize (q : ℚ) : ℕ := 1 + bits q.num.natAbs + bits q.den

/-- Size of an instance: the number of points, every entry of the distance matrix, each
cell (one symbol for its label and the binary length of its value), and the threshold. -/
def size (I : Instance) : ℕ :=
  bits I.numPoints
    + (I.dist.map (fun row => 1 + (row.map ratSize).sum)).sum
    + (I.cells.map (fun c => 1 + bits c.2)).sum
    + ratSize I.tau

/-- The distance `δ(i, j)` read from the distance matrix. -/
def Instance.δ (I : Instance) (i j : ℕ) : ℚ :=
  (I.dist.getD i []).getD j 0

/-- The distance matrix is an `n × n` matrix defining a metric on the points `0, …, n-1`:
positivity (`δ(x,y) ≥ 0`, and `δ(x,y) = 0` iff `x = y`), symmetry, and the triangle
inequality. -/
def Instance.IsFiniteMetric (I : Instance) : Prop :=
  I.dist.length = I.numPoints ∧
  (∀ row ∈ I.dist, row.length = I.numPoints) ∧
  ∀ x < I.numPoints, ∀ y < I.numPoints,
    0 ≤ I.δ x y ∧ (I.δ x y = 0 ↔ x = y) ∧ I.δ x y = I.δ y x ∧
    ∀ z < I.numPoints, I.δ x z ≤ I.δ x y + I.δ y z

/-- A database (list of labelled cells with values) is over the domain `M = {0, …, n-1}`. -/
def IsOver (n : ℕ) (db : List (Attr × ℕ)) : Prop :=
  ∀ c ∈ db, c.2 < n

/-- `|D[A]⁻¹(v)|`: the number of `A`-cells of the database whose value is `v`. -/
def countAt (db : List (Attr × ℕ)) (a : Attr) (v : ℕ) : ℕ :=
  db.countP (fun c => c.1 = a ∧ c.2 = v)

/-- The inclusion constraint `Γ_{A₁ ⊑ A₂}(v) = {(i₁, i₂) | i₁ = 0 or i₂ > 0}`, as a
predicate on coincidence profiles `(i₁, i₂)`. -/
def InclusionConstraint (i₁ i₂ : ℕ) : Prop :=
  i₁ = 0 ∨ 0 < i₂

/-- `D ⊨ Γ_{A₁ ⊑ A₂}` over the domain `M = {0, …, n-1}`: the coincidence profile
`p_D(v) = (|D[A₁]⁻¹(v)|, |D[A₂]⁻¹(v)|)` of every value `v ∈ M` belongs to `Γ(v)`. -/
def Satisfies (n : ℕ) (db : List (Attr × ℕ)) : Prop :=
  ∀ v < n, InclusionConstraint (countAt db .A1 v) (countAt db .A2 v)

/-- `E` is a `(δ ≤ τ)`-repair of the database `I.cells`: `E` has the same cells as `D`
(position by position, with the same labels), its values lie in `M`, it satisfies
`Γ_{A₁ ⊑ A₂}`, and every cell moves by at most `τ`, i.e. `δ(D(c), E(c)) ≤ τ`. -/
def Instance.IsBoundedRepair (I : Instance) (E : List (Attr × ℕ)) : Prop :=
  List.Forall₂ (fun c e => c.1 = e.1 ∧ e.2 < I.numPoints ∧ I.δ c.2 e.2 ≤ I.tau) I.cells E ∧
  Satisfies I.numPoints E

/-- Yes-instances: the input is well formed (a finite metric, a threshold `τ > 0`, and an
inconsistent database over `M`), and some `(δ ≤ τ)`-repair exists. -/
def IsYes (I : Instance) : Prop :=
  I.IsFiniteMetric ∧
  0 < I.tau ∧
  IsOver I.numPoints I.cells ∧
  ¬ Satisfies I.numPoints I.cells ∧
  ∃ E : List (Attr × ℕ), I.IsBoundedRepair E

end Problem
