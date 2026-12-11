import Mathlib

/-!
# k-Minimal Sufficient Reason({0,1}, D_H)

Definitions of the decision problems `k-Minimal Sufficient Reason({0, 1}, D_H)`
(Barceló, Kozachinskiy, Romero, Subercaseaux, Verschae, "Explaining k-Nearest Neighbors:
Abductive and Counterfactual Explanations", PODS 2025, Section 3.1 and Theorem 7.4),
one decision problem for each odd integer `k ≥ 3`.

Vectors of `{0,1}^n` are lists of booleans of length `n` (`true` = 1, `false` = 0).
Components are indexed `0, …, n-1` (the paper writes `1, …, n`).
-/

namespace Problem

/-- The fixed part of the input: an odd integer `k ≥ 3` (the `k` of the `k`-NN classifier). -/
def Param : Type := {k : ℕ // Odd k ∧ 3 ≤ k}

/-- The measured part of the input of `k-Minimal Sufficient Reason({0,1}, D_H)`:
two sets `S⁺, S⁻ ⊆ {0,1}^n` of positive and negative examples, an input vector
`x ∈ {0,1}^n`, and a set `X` of components. The dimension `n` is the length of `x`. -/
structure Instance : Type where
  /-- positive examples `S⁺` -/
  pos : Finset (List Bool)
  /-- negative examples `S⁻` -/
  neg : Finset (List Bool)
  /-- the input vector `x̄` -/
  x : List Bool
  /-- the set of components `X` (0-indexed) -/
  X : Finset ℕ

/-- Size of an instance: every vector costs its length plus one (a separator), every
component index of `X` costs the length of its binary representation plus one. -/
def size (I : Instance) : ℕ :=
  (∑ v ∈ I.pos, (v.length + 1)) + (∑ v ∈ I.neg, (v.length + 1)) + (I.x.length + 1)
    + (∑ i ∈ I.X, (Nat.size i + 1)) + 1

/-- Hamming distance `d_n` between two vectors of `{0,1}^n` (number of differing components). -/
def hamming (u v : List Bool) : ℕ :=
  (List.zipWith (fun a b => a != b) u v).count true

/-- The `k`-NN classification function `f^k_{S⁺,S⁻}` (optimistic tie-breaking):
`f^k_{S⁺,S⁻}(z) = 1` iff there is `T ⊆ S⁺ ∪ S⁻` with `|T| = k` such that the majority of the
points of `T` belong to `S⁺` and `d(z, y) ≤ d(z, w)` for all `y ∈ T` and `w ∈ (S⁺ ∪ S⁻) \ T`.
This predicate states `f^k_{S⁺,S⁻}(z) = 1`. -/
def classifiesPositive (k : ℕ) (pos neg : Finset (List Bool)) (z : List Bool) : Prop :=
  ∃ T : Finset (List Bool), T ⊆ pos ∪ neg ∧ T.card = k ∧ k < 2 * (T ∩ pos).card ∧
    ∀ y ∈ T, ∀ w ∈ (pos ∪ neg) \ T, hamming z y ≤ hamming z w

/-- `X` is a sufficient reason for `x̄` with respect to `f^k_{S⁺,S⁻}`: every `ȳ ∈ {0,1}^n`
that agrees with `x̄` on all components in `X` gets the same classification as `x̄`. -/
def IsSufficientReason (k : ℕ) (pos neg : Finset (List Bool)) (x : List Bool)
    (X : Finset ℕ) : Prop :=
  ∀ y : List Bool, y.length = x.length → (∀ i ∈ X, y[i]? = x[i]?) →
    (classifiesPositive k pos neg y ↔ classifiesPositive k pos neg x)

/-- `X` is a minimal sufficient reason: it is a sufficient reason and no `Y ⊊ X` is one. -/
def IsMinimalSufficientReason (k : ℕ) (pos neg : Finset (List Bool)) (x : List Bool)
    (X : Finset ℕ) : Prop :=
  IsSufficientReason k pos neg x X ∧ ¬ ∃ Y : Finset ℕ, Y ⊂ X ∧ IsSufficientReason k pos neg x Y

/-- Input conditions of the paper: `n > 0`, `S⁺, S⁻ ⊆ {0,1}^n`, `X ⊆ {1,…,n}`
(here `{0,…,n-1}`), and `|S⁺ ∪ S⁻| ≥ k`. -/
def WellFormed (k : ℕ) (I : Instance) : Prop :=
  0 < I.x.length ∧
  (∀ v ∈ I.pos, v.length = I.x.length) ∧
  (∀ v ∈ I.neg, v.length = I.x.length) ∧
  I.X ⊆ Finset.range I.x.length ∧
  k ≤ (I.pos ∪ I.neg).card

/-- Yes-instances of `k-Minimal Sufficient Reason({0,1}, D_H)`: well-formed inputs where
`X` is a minimal sufficient reason for `x̄` with respect to `f^k_{S⁺,S⁻}`. -/
def IsYes (k : Param) (I : Instance) : Prop :=
  WellFormed k.val I ∧ IsMinimalSufficientReason k.val I.pos I.neg I.x I.X

end Problem
