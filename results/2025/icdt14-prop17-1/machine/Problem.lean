import Mathlib

/-!
# Existence of a (δ ≤ τ)-repair, single attribute, uniform coincidence constraint

Kaminsky, Kimelfeld, Livshits, Naumann, Wajc, "Repairing Databases over Metric Spaces
with Coincidence Constraints", Proposition 17 (published numbering), case 1:
the signature is `A = (A₁)` (a single attribute) and the coincidence constraint `Γ`
is uniform.

The question: given a finite metric `(M, δ)`, a uniform coincidence constraint `Γ`,
an inconsistent database `D` over `M`, and a threshold `τ > 0`, does there exist a
`(δ ≤ τ)`-repair of `D`, i.e. a database `E` with `Cells(E) = Cells(D)`, `E ⊨ Γ`,
and `δ(D(c), E(c)) ≤ τ` for every cell `c`?

Encoding:
* the point set `M` is `{0, …, n-1}` where `n = dist.length`;
  the metric `δ` is the `n × n` matrix `dist` of rational distances;
* with a single attribute, a coincidence profile `p_D(v)` is a 1-tuple, i.e. one
  natural number (the number of cells whose value is `v`); a uniform `Γ` is a single
  finite set of such profiles, `gamma : Finset ℕ`;
* the cells of `D` are the positions `0, …, k-1` of the list `cells`, and the value
  of the `i`-th cell is the point `cells[i]` (all cells carry the attribute `A₁`);
* `tau` is the threshold `τ`.
-/

namespace Problem

/-- An instance: a finite metric given by its distance matrix, a uniform coincidence
constraint over a single attribute (a finite set of allowed cell counts), a database
(the list of the values of its cells), and a threshold. -/
structure Instance where
  /-- Distance matrix of the metric `(M, δ)`, `M = {0, …, dist.length - 1}`;
  `δ(i, j)` is the `j`-th entry of the `i`-th row. -/
  dist : List (List ℚ)
  /-- The uniform coincidence constraint `Γ ⊆ ℕ¹`: the allowed numbers of cells at a point. -/
  gamma : Finset ℕ
  /-- The database `D`: cell `i` (for `i < cells.length`) has value `cells[i] ∈ M`. -/
  cells : List ℕ
  /-- The threshold `τ`. -/
  tau : ℚ
  deriving DecidableEq

namespace Instance

/-- Number of points of the metric space, `|M|`. -/
def numPoints (I : Instance) : ℕ := I.dist.length

/-- The distance `δ(i, j)` read from the matrix (`0` outside the matrix). -/
def δ (I : Instance) (i j : ℕ) : ℚ := (I.dist.getD i []).getD j 0

/-- Number of cells of the database, `|Cells(D)|`. -/
def numCells (I : Instance) : ℕ := I.cells.length

/-- The value `D(c)` of cell `c`. -/
def D (I : Instance) (c : Fin I.numCells) : ℕ := I.cells.get c

/-- The distance matrix is square: every row has `|M|` entries. -/
def DistIsSquare (I : Instance) : Prop :=
  ∀ row ∈ I.dist, row.length = I.numPoints

/-- `(M, δ)` is a metric space: positivity (with `δ(x,y) = 0 ↔ x = y`), symmetry,
and the triangle inequality, for all points of `M`. -/
def IsMetric (I : Instance) : Prop :=
  (∀ x < I.numPoints, ∀ y < I.numPoints, 0 ≤ I.δ x y) ∧
  (∀ x < I.numPoints, ∀ y < I.numPoints, I.δ x y = 0 ↔ x = y) ∧
  (∀ x < I.numPoints, ∀ y < I.numPoints, I.δ x y = I.δ y x) ∧
  (∀ x < I.numPoints, ∀ y < I.numPoints, ∀ z < I.numPoints,
    I.δ x z ≤ I.δ x y + I.δ y z)

/-- `D` is a database over `M`: `Vals(D) ⊆ M`. -/
def DatabaseOverM (I : Instance) : Prop :=
  ∀ v ∈ I.cells, v < I.numPoints

/-- The coincidence profile `p_E(v)` of a point `v` for an assignment `E` of points to
the cells: with a single attribute, the number of cells `c` with `E(c) = v`. -/
def profile (I : Instance) (E : Fin I.numCells → ℕ) (v : ℕ) : ℕ :=
  (Finset.univ.filter (fun c => E c = v)).card

/-- `E ⊨ Γ`: for every point `v ∈ M`, the profile `p_E(v)` belongs to `Γ`. -/
def Satisfies (I : Instance) (E : Fin I.numCells → ℕ) : Prop :=
  ∀ v < I.numPoints, I.profile E v ∈ I.gamma

/-- `D` is inconsistent: `D ⊭ Γ`. -/
def Inconsistent (I : Instance) : Prop :=
  ¬ I.Satisfies I.D

/-- `E` is a `(δ ≤ τ)`-repair of `D`: a database over `M` with the same cells as `D`,
satisfying `Γ`, in which every cell moves by distance at most `τ`. -/
def IsBoundedRepair (I : Instance) (E : Fin I.numCells → ℕ) : Prop :=
  (∀ c, E c < I.numPoints) ∧ I.Satisfies E ∧ ∀ c, I.δ (I.D c) (E c) ≤ I.tau

end Instance

/-- Binary length of a natural number (at least one bit). -/
def natBits (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Length of a rational number written as a signed numerator and a denominator in binary. -/
def ratBits (q : ℚ) : ℕ := 1 + natBits q.num.natAbs + natBits q.den

/-- Size of an instance: the binary lengths of all entries of the distance matrix, of all
profiles in `Γ`, of the values of all cells, and of the threshold `τ`. -/
def size (I : Instance) : ℕ :=
  (I.dist.map (fun row => 1 + (row.map ratBits).sum)).sum +
  (I.gamma.sum natBits) +
  (I.cells.map natBits).sum +
  ratBits I.tau + 1

/-- Yes-instances: the input is a well-formed instance (square distance matrix defining a
metric, database over `M`, threshold `τ > 0`, database inconsistent w.r.t. `Γ`), and some
`(δ ≤ τ)`-repair of `D` exists. -/
def IsYes (I : Instance) : Prop :=
  I.DistIsSquare ∧ I.IsMetric ∧ I.DatabaseOverM ∧ 0 < I.tau ∧ I.Inconsistent ∧
  ∃ E : Fin I.numCells → ℕ, I.IsBoundedRepair E

end Problem
