import Mathlib

/-!
# Existence of a (δ ≤ τ)-repair (Kaminsky, Kimelfeld, Livshits, Naumann, Wajc, ICDT 2025)

The decision problem of Proposition 17 (first sentence) of the published paper:
given a finite metric `(M, δ)`, a coincidence constraint `Γ` over `M`, an
inconsistent database `D` over `M`, and a threshold `τ > 0`, does there exist a
`(δ ≤ τ)`-repair of `D`, i.e. a database `E` with `Cells(E) = Cells(D)`,
`E ⊨ Γ`, and `δ(D(c), E(c)) ≤ τ` for every cell `c`?

Encoding.
* The signature `A = (A₁, …, A_q)` is represented by its length `q`; the
  attribute `A_{j+1}` is the index `j < q`.
* The metric space has the points `0, …, n-1` (`n = numPoints`), and `δ` is
  given by its distance matrix `dist` (row `x`, column `y` holds `δ(x, y)`),
  with rational entries.
* The coincidence constraint lists, for each point `v < n`, the finite set
  `Γ(v)` of allowed coincidence profiles, each profile a list of `q` naturals.
* A database is a list of cells; each cell is a pair `(j, v)` of its label
  (attribute index `j`) and its value (point `v`). A cell is identified with
  its position in the list.
-/

namespace Problem

/-- An instance: a signature length `q`, a finite metric given by its distance
matrix, an explicit coincidence constraint, a database, and a threshold. -/
structure Instance where
  /-- `q`, the number of attributes of the signature `(A₁, …, A_q)`. -/
  numAttrs : ℕ
  /-- `|M|`; the points of the metric space are `0, …, numPoints - 1`. -/
  numPoints : ℕ
  /-- The distance matrix: entry `y` of row `x` is `δ(x, y)`. -/
  dist : List (List ℚ)
  /-- Entry `v` is the list of coincidence profiles in `Γ(v)`. -/
  constraint : List (List (List ℕ))
  /-- The database `D`: the list of its cells, each given as
  (attribute index of its label, point of its value). -/
  cells : List (ℕ × ℕ)
  /-- The threshold `τ`. -/
  threshold : ℚ

/-- A database over the cells of an instance: list of (label, value) pairs. -/
abbrev Database := List (ℕ × ℕ)

variable (I : Instance)

/-- The distance `δ(x, y)` read from the distance matrix. -/
def δ (x y : ℕ) : ℚ := (I.dist.getD x []).getD y 0

/-- The set `Γ(v)` of allowed coincidence profiles at the point `v`. -/
def Γ (v : ℕ) : List (List ℕ) := I.constraint.getD v []

/-- The coincidence profile `p_D(v) = (|D[A₁]⁻¹(v)|, …, |D[A_q]⁻¹(v)|)`. -/
def profile (D : Database) (v : ℕ) : List ℕ :=
  (List.range I.numAttrs).map fun j => D.count (j, v)

/-- `D ⊨ Γ`: the coincidence profile of every point `v ∈ M` is in `Γ(v)`. -/
def Satisfies (D : Database) : Prop :=
  ∀ v < I.numPoints, profile I D v ∈ Γ I v

/-- The data of the instance has the declared shapes: an `n × n` matrix, one
constraint entry per point, profiles of length `q`, and cells whose labels are
attributes of the signature and whose values are points of `M`. -/
def WellFormed : Prop :=
  I.dist.length = I.numPoints ∧
  (∀ row ∈ I.dist, row.length = I.numPoints) ∧
  I.constraint.length = I.numPoints ∧
  (∀ Γv ∈ I.constraint, ∀ p ∈ Γv, p.length = I.numAttrs) ∧
  (∀ c ∈ I.cells, c.1 < I.numAttrs ∧ c.2 < I.numPoints)

/-- `(M, δ)` is a metric space: positivity, symmetry, triangle inequality. -/
def IsMetric : Prop :=
  ∀ x < I.numPoints, ∀ y < I.numPoints,
    0 ≤ δ I x y ∧ (δ I x y = 0 ↔ x = y) ∧ δ I x y = δ I y x ∧
    ∀ z < I.numPoints, δ I x z ≤ δ I x y + δ I y z

/-- `E` is a `(δ ≤ τ)`-repair of the database `D = I.cells`: it has the same
cells (same positions and labels) with values in `M`, satisfies `Γ`, and moves
each cell by distance at most `τ`. -/
def IsBoundedRepair (E : Database) : Prop :=
  List.Forall₂
    (fun c e => e.1 = c.1 ∧ e.2 < I.numPoints ∧ δ I c.2 e.2 ≤ I.threshold)
    I.cells E ∧
  Satisfies I E

/-- Yes-instances: well-formed inputs where `(M, δ)` is a metric, `τ > 0`, the
database `D` is inconsistent (`D ⊭ Γ`), and some `(δ ≤ τ)`-repair of `D` exists. -/
def IsYes : Prop :=
  WellFormed I ∧ IsMetric I ∧ 0 < I.threshold ∧ ¬ Satisfies I I.cells ∧
  ∃ E : Database, IsBoundedRepair I E

/-- Length of the binary representation of a natural number (at least 1). -/
def natSize (n : ℕ) : ℕ := max (Nat.size n) 1

/-- Size of a rational number: sign bit, binary numerator and denominator. -/
def ratSize (r : ℚ) : ℕ := 1 + natSize r.num.natAbs + natSize r.den

/-- Size of an instance: all numbers in binary, plus one unit per list
entry and per list. -/
def size : ℕ :=
  natSize I.numAttrs + natSize I.numPoints +
  (I.dist.map fun row => 1 + (row.map fun d => 1 + ratSize d).sum).sum +
  (I.constraint.map fun Γv =>
    1 + (Γv.map fun p => 1 + (p.map fun i => 1 + natSize i).sum).sum).sum +
  (I.cells.map fun c => 1 + natSize c.1 + natSize c.2).sum +
  ratSize I.threshold

end Problem
