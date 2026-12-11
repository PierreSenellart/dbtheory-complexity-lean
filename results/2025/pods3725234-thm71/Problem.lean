import Mathlib

/-!
# k-Counterfactual Explanation({0,1}, D_H)

Definitions of the decision problems `k-Counterfactual Explanation({0, 1}, D_H)`
of Barceló, Kozachinskiy, Romero, Subercaseaux and Verschae,
"Explaining k-Nearest Neighbors: Abductive and Counterfactual Explanations"
(PODS 2025), one problem for each fixed odd integer `k ≥ 1`.

Vectors of `{0,1}^n` are represented as lists of booleans of length `n`
(`true` standing for `1`, `false` for `0`).
-/

namespace Problem

/-- The fixed part of the input: an odd natural number `k` (hence `k ≥ 1`),
the number of neighbours used by the k-NN classifier. -/
def Param : Type := {k : ℕ // Odd k}

/-- The measured part of the input of `k-Counterfactual Explanation({0,1}, D_H)`:
the set `S⁺` of positive examples, the set `S⁻` of negative examples, the vector
`x̄`, and the positive rational bound `ℓ`, given as `ellNum / ellDen`.
The dimension `n` is the length of `x`. -/
structure Instance : Type where
  /-- Positive examples `S⁺ ⊆ {0,1}^n`. -/
  Splus : Finset (List Bool)
  /-- Negative examples `S⁻ ⊆ {0,1}^n`. -/
  Sminus : Finset (List Bool)
  /-- The input vector `x̄ ∈ {0,1}^n`. -/
  x : List Bool
  /-- Numerator of the rational bound `ℓ`. -/
  ellNum : ℕ
  /-- Denominator of the rational bound `ℓ`. -/
  ellDen : ℕ
  deriving DecidableEq

/-- Size of an instance: one bit per component of each vector (plus one unit per
vector), and the binary lengths of the numerator and denominator of `ℓ`. -/
def size (I : Instance) : ℕ :=
  (I.Splus.sum fun v => v.length + 1) + (I.Sminus.sum fun v => v.length + 1)
    + (I.x.length + 1) + (Nat.size I.ellNum + 1) + (Nat.size I.ellDen + 1)

/-- Hamming distance `d_n(u, v)`: the number of positions at which the two vectors
differ (used on vectors of the same length `n`). -/
def hamming (u v : List Bool) : ℕ :=
  ((List.zip u v).filter fun p => p.1 ≠ p.2).length

/-- The optimistic k-NN classifier: `f^k_{S⁺,S⁻}(x̄) = 1` iff there is a subset
`T ⊆ S⁺ ∪ S⁻` of size `k` such that the majority of the points of `T` belong to
`S⁺` and `d(x̄, ȳ) ≤ d(x̄, z̄)` for all `ȳ ∈ T` and `z̄ ∈ (S⁺ ∪ S⁻) \ T`. -/
def classifiesPositive (k : ℕ) (Splus Sminus : Finset (List Bool)) (x : List Bool) : Prop :=
  ∃ T : Finset (List Bool), T ⊆ Splus ∪ Sminus ∧ T.card = k ∧
    k < 2 * (T.filter fun t => t ∈ Splus).card ∧
    ∀ y ∈ T, ∀ z ∈ (Splus ∪ Sminus) \ T, hamming x y ≤ hamming x z

/-- Well-formedness of an instance for a given `k`: the dimension `n = |x̄|` is
positive, all vectors of `S⁺ ∪ S⁻` lie in `{0,1}^n`, the standing assumption
`|S⁺ ∪ S⁻| ≥ k` holds, and `ℓ = ellNum / ellDen` is a well-defined rational
with `ℓ > 0`. -/
def WellFormed (k : ℕ) (I : Instance) : Prop :=
  0 < I.x.length ∧
  (∀ v ∈ I.Splus ∪ I.Sminus, v.length = I.x.length) ∧
  k ≤ (I.Splus ∪ I.Sminus).card ∧
  0 < I.ellDen ∧ 0 < I.ellNum

/-- Yes-instances of `k-Counterfactual Explanation({0,1}, D_H)`: the instance is
well formed and there is a vector `ȳ ∈ {0,1}^n` with
`f^k_{S⁺,S⁻}(x̄) ≠ f^k_{S⁺,S⁻}(ȳ)` and `d_n(x̄, ȳ) ≤ ℓ`
(written `d_n(x̄, ȳ) · ellDen ≤ ellNum`). -/
def IsYes (p : Param) (I : Instance) : Prop :=
  WellFormed p.1 I ∧
  ∃ y : List Bool, y.length = I.x.length ∧
    ¬ (classifiesPositive p.1 I.Splus I.Sminus I.x ↔
        classifiesPositive p.1 I.Splus I.Sminus y) ∧
    hamming I.x y * I.ellDen ≤ I.ellNum

end Problem
