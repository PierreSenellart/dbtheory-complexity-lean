import Mathlib

/-!
# `k`-Counterfactual Explanation(ℝ, D₁) with `|S⁺| = |S⁻| = (k + 1)/2`

Decision problems from Barceló, Kozachinskiy, Romero, Subercaseaux, Verschae,
"Explaining k-Nearest Neighbors: Abductive and Counterfactual Explanations"
(PODS 2025), Theorem 6.1 (Theorem 4 of the full version).

For each fixed odd integer `k ≥ 1` there is one decision problem. Its input is
two sets `S⁺, S⁻ ⊆ ℝⁿ`, a vector `x̄ ∈ ℝⁿ` and a rational `ℓ > 0`, with
`|S⁺| = |S⁻| = (k + 1)/2`; the answer is yes iff some `ȳ ∈ ℝⁿ` with
`‖x̄ - ȳ‖₁ ≤ ℓ` is classified differently from `x̄` by the `k`-NN classifier
`f^k_{S⁺,S⁻}` under the ℓ₁ distance (with the paper's optimistic tie-breaking).
-/

namespace Problem

/-! ## The continuous setting `(ℝ, D₁)` and `k`-NN classification -/

/-- The ℓ₁ distance `d_n` on `ℝⁿ` (the family `D₁` of the paper). -/
def l1Dist {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i, |u i - v i|

/-- The `k`-NN classification function of the paper, with optimistic tie-breaking:
`f^k_{S⁺,S⁻}(x̄) = 1` iff there is a subset `T ⊆ S⁺ ∪ S⁻` of size `k` such that
the majority of the points of `T` belong to `S⁺` and `d(x̄, ȳ) ≤ d(x̄, z̄)` for all
`ȳ ∈ T` and `z̄ ∈ (S⁺ ∪ S⁻) \ T`. This predicate states `f^k_{S⁺,S⁻}(x̄) = 1`;
its negation states `f^k_{S⁺,S⁻}(x̄) = 0`. -/
def knnPositive {n : ℕ} (k : ℕ) (Spos Sneg : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  ∃ T : Set (Fin n → ℝ), T ⊆ Spos ∪ Sneg ∧ T.ncard = k ∧
    k < 2 * (T ∩ Spos).ncard ∧
    ∀ y ∈ T, ∀ z ∈ (Spos ∪ Sneg) \ T, l1Dist x y ≤ l1Dist x z

/-- `ȳ` is a counterfactual explanation for `x̄` with respect to `f^k_{S⁺,S⁻}`:
`f^k_{S⁺,S⁻}(x̄) ≠ f^k_{S⁺,S⁻}(ȳ)`. -/
def IsCounterfactual {n : ℕ} (k : ℕ) (Spos Sneg : Set (Fin n → ℝ))
    (x y : Fin n → ℝ) : Prop :=
  ¬ (knnPositive k Spos Sneg x ↔ knnPositive k Spos Sneg y)

/-! ## Encoding of inputs -/

/-- The fixed part of the input: an odd integer `k ≥ 1` (for natural numbers,
oddness implies `k ≥ 1`). -/
def Param : Type := {k : ℕ // Odd k}

/-- An input of `k`-Counterfactual Explanation(ℝ, D₁), with rational entries.
A vector of `ℝⁿ` is a list of `n` rationals; the dimension `n` is the length of
`x`. Each of the sets `S⁺`, `S⁻` is a list of vectors without repetitions. -/
structure Instance : Type where
  /-- The positive examples `S⁺`. -/
  Spos : List (List ℚ)
  /-- The negative examples `S⁻`. -/
  Sneg : List (List ℚ)
  /-- The vector `x̄` to be explained. -/
  x : List ℚ
  /-- The distance bound `ℓ`. -/
  ell : ℚ

/-- Bit size of an integer: length of the binary representation of its absolute
value, plus one bit for the sign. -/
def intSize (z : ℤ) : ℕ := Nat.size z.natAbs + 1

/-- Bit size of a rational, written as a reduced fraction `num / den`. -/
def ratSize (q : ℚ) : ℕ := intSize q.num + Nat.size q.den

/-- Size of a vector: the sizes of its entries, plus one per entry for the
separators. -/
def vecSize (v : List ℚ) : ℕ := (v.map fun q => ratSize q + 1).sum + 1

/-- Size of a set of vectors given as a list. -/
def vecListSize (S : List (List ℚ)) : ℕ := (S.map vecSize).sum + 1

/-- The size of an instance: total binary encoding length of all numbers in it,
plus separators. -/
def size (I : Instance) : ℕ :=
  vecListSize I.Spos + vecListSize I.Sneg + vecSize I.x + ratSize I.ell

/-- The dimension `n` of an instance. -/
def Instance.dim (I : Instance) : ℕ := I.x.length

/-- The real vector of `ℝⁿ` denoted by a list of rationals (of length `n`). -/
def toVec (n : ℕ) (v : List ℚ) : Fin n → ℝ :=
  fun i => ((v.getD i.val 0 : ℚ) : ℝ)

/-- The subset of `ℝⁿ` denoted by a list of rational vectors. -/
def toSet (n : ℕ) (S : List (List ℚ)) : Set (Fin n → ℝ) :=
  {p | ∃ v ∈ S, toVec n v = p}

/-- The input is well formed for the problem with parameter `k`: `n > 0`, every
vector has dimension `n`, `S⁺` and `S⁻` are lists without repetitions encoding
sets with `|S⁺| = |S⁻| = (k + 1)/2`, the paper's standing assumption
`|S⁺ ∪ S⁻| ≥ k` holds, and `ℓ > 0`. -/
def WellFormed (k : ℕ) (I : Instance) : Prop :=
  0 < I.dim ∧
  (∀ v ∈ I.Spos, v.length = I.dim) ∧
  (∀ v ∈ I.Sneg, v.length = I.dim) ∧
  I.Spos.Nodup ∧ I.Sneg.Nodup ∧
  I.Spos.length = (k + 1) / 2 ∧ I.Sneg.length = (k + 1) / 2 ∧
  k ≤ (toSet I.dim I.Spos ∪ toSet I.dim I.Sneg).ncard ∧
  0 < I.ell

/-- Yes-instances of `k`-Counterfactual Explanation(ℝ, D₁) restricted to
`|S⁺| = |S⁻| = (k + 1)/2`: the input is well formed and there is `ȳ ∈ ℝⁿ` with
`d₁(x̄, ȳ) ≤ ℓ` and `f^k_{S⁺,S⁻}(x̄) ≠ f^k_{S⁺,S⁻}(ȳ)`. -/
def IsYes (p : Param) (I : Instance) : Prop :=
  WellFormed p.val I ∧
  ∃ y : Fin I.dim → ℝ,
    l1Dist (toVec I.dim I.x) y ≤ (I.ell : ℝ) ∧
    IsCounterfactual p.val (toSet I.dim I.Spos) (toSet I.dim I.Sneg)
      (toVec I.dim I.x) y

end Problem
