import Mathlib

/-!
# Membership in the region `Δ(DC)` (Im, Moseley, Ngo, Pruhs, PODS 2025, Lemma 6.1)

Given a set `DC` of degree constraints over the variables `[n]` and a nonnegative
vector `δ̂` indexed by `DC`, decide whether `δ̂ ∉ Δ(DC)`, where `Δ(DC)` is the
feasible region (over the `δ` variables) of the linear program `D^simple_δ`
(equation (9) of the paper):

  `∑_{i ∈ [k] : X_i ⊆ V, Y_i ⊈ V} δ_i ≥ 1` for all `V ⊊ [n]`, and `δ ≥ 0`.

Promise: `λ δ̂ ∈ Δ(DC)` for some real `λ > 1`.
-/

namespace Problem

/-- A degree constraint `(X, Y, c)` over the variables `[n] = Fin n`.
The real number `c` is given through the positive integer `2^c`, stored in `bound`. -/
structure DegreeConstraint (n : ℕ) where
  X : Finset (Fin n)
  Y : Finset (Fin n)
  /-- the positive integer `2^c` -/
  bound : ℕ
  deriving DecidableEq

/-- One degree constraint of `DC` together with its coordinate `δ̂ = num / den`
of the input vector. -/
structure Entry (n : ℕ) where
  constraint : DegreeConstraint n
  num : ℕ
  den : ℕ
  deriving DecidableEq

/-- An instance: the number `n` of variables, and the list of degree constraints of `DC`
(the `i`-th entry being the `i`-th constraint), each with its coordinate of `δ̂`. -/
structure Instance where
  n : ℕ
  entries : List (Entry n)

/-- The degree constraints of an instance, as a list indexed by `Fin k`, `k = |DC|`. -/
def Instance.dc (I : Instance) : List (DegreeConstraint I.n) :=
  I.entries.map Entry.constraint

/-- The region `Δ(DC) ⊆ ℝ^{|DC|}`: the vectors `δ ≥ 0` such that for every `V ⊊ [n]`,
`∑_{i : X_i ⊆ V, Y_i ⊈ V} δ_i ≥ 1`. -/
def Delta {n : ℕ} (DC : List (DegreeConstraint n)) : Set (Fin DC.length → ℝ) :=
  { δ | (∀ i, 0 ≤ δ i) ∧
        ∀ V : Finset (Fin n), V ≠ Finset.univ →
          1 ≤ ∑ i ∈ Finset.univ.filter
                (fun i : Fin DC.length => (DC.get i).X ⊆ V ∧ ¬ (DC.get i).Y ⊆ V), δ i }

/-- The input vector `δ̂ ∈ ℝ_{≥0}^{|DC|}`, with coordinates `num / den`. -/
noncomputable def Instance.deltaHat (I : Instance) : Fin I.dc.length → ℝ :=
  fun i => ((I.entries.get (Fin.cast (by simp [Instance.dc]) i)).num : ℝ) /
           ((I.entries.get (Fin.cast (by simp [Instance.dc]) i)).den : ℝ)

/-- Well-formedness of an instance: every degree constraint satisfies `X ⊆ Y` and has a
positive integer bound `2^c ≥ 1`; the constraints of `DC` are pairwise distinct (`DC` is
a set); every coordinate of `δ̂` has a positive denominator. -/
def WellFormed (I : Instance) : Prop :=
  (∀ e ∈ I.entries, e.constraint.X ⊆ e.constraint.Y ∧ 1 ≤ e.constraint.bound ∧ 1 ≤ e.den) ∧
  I.dc.Nodup

/-- Size of an instance: `n` (one unit per variable), plus, for each degree constraint,
`⌈log₂⌉`-size encodings of the elements of `X` and `Y`, of `2^c`, and of the numerator and
denominator of its coordinate of `δ̂`. -/
def size (I : Instance) : ℕ :=
  I.n + (I.entries.map (fun e =>
    1 + (e.constraint.X.card + e.constraint.Y.card) * Nat.size I.n
      + Nat.size e.constraint.bound + Nat.size e.num + Nat.size e.den)).sum

/-- Yes-instances: well-formed instances with `δ̂ ∉ Δ(DC)`. -/
def IsYes (I : Instance) : Prop :=
  WellFormed I ∧ I.deltaHat ∉ Delta I.dc

/-- The promise: `λ δ̂ ∈ Δ(DC)` for some real `λ > 1`. -/
def Promise (I : Instance) : Prop :=
  ∃ lam : ℝ, 1 < lam ∧ lam • I.deltaHat ∈ Delta I.dc

end Problem
