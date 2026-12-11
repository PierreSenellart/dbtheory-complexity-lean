import Mathlib

/-!
# Non-membership of a vector in the region `Δ(DC)` of a set of degree constraints

Paper: Im, Moseley, Ngo, Pruhs, "Efficient Algorithms for Cardinality Estimation and
Conjunctive Query Evaluation With Simple Degree Constraints", Section 6, Lemma 6.1
(first sentence).

Variables are the natural numbers `0, …, n-1` (the paper's `[n]`). A degree constraint is a
pair `(X, Y)` of finite sets of variables with `X ⊆ Y ⊆ [n]`. For a collection
`DC = ((X₁,Y₁), …, (X_k,Y_k))`, the region `Δ(DC) ⊆ ℝ^k` is the feasible region of the LP
`D^simple_δ` (equation (14) of the paper):

  `δ ≥ 0`  and  `∑_{i ∈ [k] : X_i ⊆ V, Y_i ⊈ V} δ_i ≥ 1`  for every `V ⊊ [n]`.

The problem: given `DC` and `δ̂ ∈ ℝ_{≥0}^{|DC|}` (here with nonnegative rational entries),
decide whether `δ̂ ∉ Δ(DC)`.
-/

namespace Problem

/-- A degree constraint `(X, Y)`; its bound `c` does not enter `Δ(DC)` and is not stored. -/
structure DegreeConstraint where
  /-- The conditioning set `X`. -/
  X : Finset ℕ
  /-- The set `Y` (required to satisfy `X ⊆ Y ⊆ [n]`). -/
  Y : Finset ℕ
  deriving DecidableEq

/-- An instance: the number `n` of variables (variables are `0, …, n-1`), the list of degree
constraints `DC = (X_i, Y_i)_{i < k}`, and the vector `δ̂`, whose `i`-th entry is the
nonnegative rational `num / den` given by the `i`-th pair `(num, den)` of `delta`. -/
structure Instance where
  /-- Number of variables. -/
  n : ℕ
  /-- The degree constraints `(X_i, Y_i)`, indexed by their position in the list. -/
  dc : List DegreeConstraint
  /-- The entries of `δ̂`, as (numerator, denominator) pairs, one per degree constraint. -/
  delta : List (ℕ × ℕ)

/-- Number of bits of the binary representation of a natural number (at least one). -/
def bitLength (a : ℕ) : ℕ := max 1 (Nat.size a)

/-- Encoding size of a finite set of variables: the sum of the bit lengths of its elements,
plus one per element as a separator. -/
def finsetSize (s : Finset ℕ) : ℕ := ∑ x ∈ s, (bitLength x + 1)

/-- Size of an instance: the bit length of `n`, plus the encoding sizes of all the sets
`X_i`, `Y_i`, plus the bit lengths of the numerators and denominators of `δ̂`, with one
extra unit per constraint and per entry of `δ̂`. -/
def size (I : Instance) : ℕ :=
  bitLength I.n
    + (I.dc.map (fun c => finsetSize c.X + finsetSize c.Y + 1)).sum
    + (I.delta.map (fun p => bitLength p.1 + bitLength p.2 + 1)).sum

/-- Well-formedness of an instance: every constraint satisfies `X_i ⊆ Y_i ⊆ [n]`, `δ̂` has
exactly `|DC|` entries, and every denominator is nonzero. -/
def WellFormed (I : Instance) : Prop :=
  (∀ c ∈ I.dc, c.X ⊆ c.Y ∧ c.Y ⊆ Finset.range I.n) ∧
  I.delta.length = I.dc.length ∧
  (∀ p ∈ I.delta, p.2 ≠ 0)

/-- The region `Δ(DC) ⊆ ℝ^{|DC|}` for `n` variables: the feasible region of the LP
`D^simple_δ`, i.e. nonnegative vectors `δ` such that for every proper subset `V ⊊ [n]`,
the entries `δ_i` of the constraints with `X_i ⊆ V` and `Y_i ⊈ V` sum to at least `1`. -/
def Delta (n : ℕ) (dc : List DegreeConstraint) : Set (Fin dc.length → ℝ) :=
  { δ | (∀ i, 0 ≤ δ i) ∧
      ∀ V : Finset ℕ, V ⊂ Finset.range n →
        1 ≤ ∑ i ∈ Finset.univ.filter
              (fun i : Fin dc.length => dc[i].X ⊆ V ∧ ¬ dc[i].Y ⊆ V), δ i }

/-- The vector `δ̂ ∈ ℝ^{|DC|}` described by an instance: entry `i` is `num_i / den_i`
(and `0` if `δ̂` has fewer than `|DC|` entries, which only happens for ill-formed
instances). -/
noncomputable def deltaHat (I : Instance) : Fin I.dc.length → ℝ :=
  fun i =>
    let p := I.delta.getD i (0, 1)
    (p.1 : ℝ) / (p.2 : ℝ)

/-- Yes-instances: well-formed instances with `δ̂ ∉ Δ(DC)`. -/
def IsYes (I : Instance) : Prop :=
  WellFormed I ∧ deltaHat I ∉ Delta I.n I.dc

end Problem
