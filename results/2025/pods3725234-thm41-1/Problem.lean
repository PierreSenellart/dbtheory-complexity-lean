import Mathlib

/-!
# `k`-Minimum Sufficient Reason(ℝ, D_p)

The family of decision problems `k`-Minimum Sufficient Reason(ℝ, D_p) of
Barceló, Kozachinskiy, Romero, Subercaseaux and Verschae,
"Explaining k-Nearest Neighbors: Abductive and Counterfactual Explanations"
(PODS 2025), Sections 2 and 3.1, for a fixed odd integer `k ≥ 1` and a fixed
integer `p > 0`.
-/

namespace Problem

/-- The fixed part of the input: an odd integer `k ≥ 1` (the number of
neighbours of the classifier) and an integer `p > 0` (the `ℓ_p`-norm defining
the metric family `D_p`). -/
structure Param : Type where
  /-- number of nearest neighbours -/
  k : ℕ
  /-- exponent of the `ℓ_p`-norm -/
  p : ℕ
  k_odd : Odd k
  p_pos : 0 < p

/-- The measured part of the input: the sets `S⁺` and `S⁻` of positive and
negative examples, the input vector `x̄`, and the size bound `ℓ`.
Vectors are lists of rational coordinates; a set of vectors is given as a list
of its elements. The dimension `n` is the length of `x`. -/
structure Instance : Type where
  /-- the positive examples `S⁺` -/
  pos : List (List ℚ)
  /-- the negative examples `S⁻` -/
  neg : List (List ℚ)
  /-- the input vector `x̄` -/
  x : List ℚ
  /-- the bound `ℓ` on the size of the sufficient reason -/
  ell : ℕ
  deriving DecidableEq

/-- Binary size of a rational number: bit lengths of numerator (absolute value)
and denominator, plus one for the sign. -/
def ratSize (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size + 1

/-- Size of a vector: sum of the sizes of its coordinates, plus one. -/
def vecSize (v : List ℚ) : ℕ := (v.map ratSize).sum + 1

/-- Size of an instance: sizes of all vectors written in it, plus the bit
length of `ℓ`. -/
def size (I : Instance) : ℕ :=
  (I.pos.map vecSize).sum + (I.neg.map vecSize).sum + vecSize I.x + I.ell.size + 1

/-- The real vector in `ℝⁿ` given by a list of rational coordinates
(coordinates beyond the length of the list are read as `0`). -/
def toVec (n : ℕ) (v : List ℚ) : Fin n → ℝ :=
  fun i => ((v.getD i.val 0 : ℚ) : ℝ)

/-- The `ℓ_p` distance `d_n(ȳ, z̄) = (∑ᵢ |ȳ[i] - z̄[i]|^p)^(1/p)` on `ℝⁿ`. -/
noncomputable def lpDist (p n : ℕ) (y z : Fin n → ℝ) : ℝ :=
  (∑ i, |y i - z i| ^ p) ^ (1 / (p : ℝ))

/-- The `k`-NN classification function `f^k_{S⁺,S⁻} : ℝⁿ → {0,1}` with the
optimistic tie-breaking rule, as a predicate (`f(ȳ) = 1`): there is a subset
`T ⊆ S⁺ ∪ S⁻` of size `k` whose majority lies in `S⁺` and such that
`d_n(ȳ, ā) ≤ d_n(ȳ, c̄)` for all `ā ∈ T` and `c̄ ∈ (S⁺ ∪ S⁻) \ T`. -/
def classifiesPositive (k p n : ℕ) (Spos Sneg : Finset (List ℚ))
    (y : Fin n → ℝ) : Prop :=
  ∃ T : Finset (List ℚ), T ⊆ Spos ∪ Sneg ∧ T.card = k ∧
    k < 2 * (T.filter (· ∈ Spos)).card ∧
    ∀ a ∈ T, ∀ c ∈ (Spos ∪ Sneg) \ T,
      lpDist p n y (toVec n a) ≤ lpDist p n y (toVec n c)

/-- `X ⊆ {1,…,n}` is a sufficient reason for `x̄` with respect to
`f^k_{S⁺,S⁻}`: every `ȳ ∈ ℝⁿ` agreeing with `x̄` on `X` is classified as `x̄`. -/
def IsSufficientReason (k p n : ℕ) (Spos Sneg : Finset (List ℚ))
    (x : Fin n → ℝ) (X : Finset (Fin n)) : Prop :=
  ∀ y : Fin n → ℝ, (∀ i ∈ X, y i = x i) →
    (classifiesPositive k p n Spos Sneg y ↔ classifiesPositive k p n Spos Sneg x)

/-- Well-formedness of an instance for parameter `P`: the dimension `n` is
positive, all example vectors lie in `ℝⁿ`, `|S⁺ ∪ S⁻| ≥ k`, and `ℓ > 0`. -/
def WellFormed (P : Param) (I : Instance) : Prop :=
  0 < I.x.length ∧
  (∀ v ∈ I.pos, v.length = I.x.length) ∧
  (∀ v ∈ I.neg, v.length = I.x.length) ∧
  P.k ≤ (I.pos.toFinset ∪ I.neg.toFinset).card ∧
  0 < I.ell

/-- Yes-instances of `k`-Minimum Sufficient Reason(ℝ, D_p): the instance is
well formed and there is a sufficient reason `X` for `x̄` with respect to
`f^k_{S⁺,S⁻}` with `|X| ≤ ℓ`. -/
def IsYes (P : Param) (I : Instance) : Prop :=
  WellFormed P I ∧
  ∃ X : Finset (Fin I.x.length), X.card ≤ I.ell ∧
    IsSufficientReason P.k P.p I.x.length I.pos.toFinset I.neg.toFinset
      (toVec I.x.length I.x) X

end Problem
