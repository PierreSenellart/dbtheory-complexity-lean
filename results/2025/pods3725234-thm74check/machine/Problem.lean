import Mathlib

/-!
# k-Check Sufficient Reason({0,1}, D_H)

Formalization of the decision problems `k-Check Sufficient Reason({0, 1}, D_H)`
of Barceló, Kozachinskiy, Romero, Subercaseaux, Verschae,
"Explaining k-Nearest Neighbors: Abductive and Counterfactual Explanations"
(PODS 2025), one problem for each fixed odd integer `k ≥ 3` (Theorem 7.4).

Vectors of `{0,1}^n` are represented as lists of booleans of length `n`
(`false` = 0, `true` = 1). Components are numbered `1, …, n` as in the paper.
-/

namespace Problem

/-- The fixed part of the input: an odd integer `k ≥ 3`. -/
def Param : Type := {k : ℕ // Odd k ∧ 3 ≤ k}

/-- The measured part of the input of `k-Check Sufficient Reason({0,1}, D_H)`:
two sets `S⁺, S⁻ ⊆ {0,1}^n`, a vector `x̄ ∈ {0,1}^n` and a set
`X ⊆ {1, …, n}` of components. The dimension `n` is the length of `x̄`. -/
structure Instance where
  /-- The positive examples `S⁺`. -/
  pos : Finset (List Bool)
  /-- The negative examples `S⁻`. -/
  neg : Finset (List Bool)
  /-- The input vector `x̄`. -/
  x : List Bool
  /-- The set `X` of components (numbered from `1`). -/
  X : Finset ℕ
  deriving DecidableEq

/-- Size of an instance: one unit per bit of every vector of `S⁺`, `S⁻` and of
`x̄`, the binary length of every index in `X`, plus one unit per element of
each of the sets (as separators). -/
def size (I : Instance) : ℕ :=
  (I.pos.sum fun v => v.length + 1) + (I.neg.sum fun v => v.length + 1)
    + (I.x.length + 1) + (I.X.sum fun i => Nat.size i + 1)

/-- The Hamming distance `d_n` on `{0,1}^n`: the number of positions at which two
vectors (of the same length `n`) differ. -/
def hamming (a b : List Bool) : ℕ :=
  ((List.zip a b).filter fun p => p.1 ≠ p.2).length

/-- The optimistic `k`-NN classifier `f^k_{S⁺,S⁻}` with respect to the Hamming
distance: `knnPos k S⁺ S⁻ z` holds iff `f^k_{S⁺,S⁻}(z) = 1`, i.e. iff there is a
subset `T ⊆ S⁺ ∪ S⁻` of size `k` such that the majority of points of `T` belong
to `S⁺` and `d(z, y) ≤ d(z, w)` for all `y ∈ T` and `w ∈ (S⁺ ∪ S⁻) \ T`.
Otherwise `f^k_{S⁺,S⁻}(z) = 0`. -/
def knnPos (k : ℕ) (pos neg : Finset (List Bool)) (z : List Bool) : Prop :=
  ∃ T : Finset (List Bool), T ⊆ pos ∪ neg ∧ T.card = k ∧
    k < 2 * (T.filter fun t => t ∈ pos).card ∧
    ∀ y ∈ T, ∀ w ∈ (pos ∪ neg) \ T, hamming z y ≤ hamming z w

/-- `X` is a sufficient reason for `x̄` with respect to `f^k_{S⁺,S⁻}` (in
dimension `n = |x̄|`): every `ȳ ∈ {0,1}^n` with `ȳ[i] = x̄[i]` for all `i ∈ X`
satisfies `f^k_{S⁺,S⁻}(x̄) = f^k_{S⁺,S⁻}(ȳ)`. Components are numbered from `1`,
so component `i` is the list entry at position `i - 1`. -/
def IsSufficientReason (k : ℕ) (pos neg : Finset (List Bool)) (x : List Bool)
    (X : Finset ℕ) : Prop :=
  ∀ y : List Bool, y.length = x.length →
    (∀ i ∈ X, x[i - 1]? = y[i - 1]?) →
    (knnPos k pos neg x ↔ knnPos k pos neg y)

/-- Well-formedness of an input for a given `k`, as required by the paper:
the dimension `n = |x̄|` is positive, all vectors of `S⁺` and `S⁻` lie in
`{0,1}^n`, `X ⊆ {1, …, n}`, and `|S⁺ ∪ S⁻| ≥ k`. -/
def WellFormed (k : ℕ) (I : Instance) : Prop :=
  0 < I.x.length ∧
  (∀ v ∈ I.pos, v.length = I.x.length) ∧
  (∀ v ∈ I.neg, v.length = I.x.length) ∧
  (∀ i ∈ I.X, 1 ≤ i ∧ i ≤ I.x.length) ∧
  k ≤ (I.pos ∪ I.neg).card

/-- Yes-instances of `k-Check Sufficient Reason({0,1}, D_H)`: well-formed inputs
`(S⁺, S⁻, x̄, X)` such that `X` is a sufficient reason for `x̄` with respect to
`f^k_{S⁺,S⁻}`. -/
def IsYes (k : Param) (I : Instance) : Prop :=
  WellFormed k.1 I ∧ IsSufficientReason k.1 I.pos I.neg I.x I.X

end Problem
