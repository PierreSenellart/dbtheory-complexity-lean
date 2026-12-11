import Mathlib

/-!
# `k`-Minimum Sufficient Reason({0,1}, D_H)

Decision problems from "Explaining k-Nearest Neighbors: Abductive and Counterfactual
Explanations" (Barceló, Kozachinskiy, Romero, Subercaseaux, Verschae, PODS 2025),
Theorem 4.1 item (2): the discrete setting, where `M = {0,1}` (modelled by `Bool`, with
`false = 0` and `true = 1`) and the distance on `{0,1}^n` is the Hamming distance.

There is one decision problem per fixed odd integer `k ≥ 1`.
-/

namespace Problem

/-- The fixed part of the input: an odd integer `k ≥ 1` (every odd natural number is `≥ 1`). -/
def Param : Type := {k : ℕ // Odd k}

/-- The measured part of the input of `k`-Minimum Sufficient Reason({0,1}, D_H):
the dimension `n`, two sets `S⁺, S⁻ ⊆ {0,1}^n`, a vector `x ∈ {0,1}^n`, and an integer `ℓ`.
Vectors of `{0,1}^n` are functions `Fin n → Bool` (component `i + 1` of the paper is `i`). -/
structure Instance : Type where
  /-- The dimension `n` of the vectors. -/
  n : ℕ
  /-- The positive examples `S⁺`. -/
  pos : Finset (Fin n → Bool)
  /-- The negative examples `S⁻`. -/
  neg : Finset (Fin n → Bool)
  /-- The input vector `x`. -/
  x : Fin n → Bool
  /-- The size bound `ℓ`. -/
  ℓ : ℕ

/-- Size of an instance: the binary length of `n` and of `ℓ`, plus one bit per component of
each vector listed in the input (the vectors of `S⁺`, those of `S⁻`, and `x`). -/
def size (I : Instance) : ℕ :=
  Nat.size I.n + (I.pos.card + I.neg.card + 1) * I.n + Nat.size I.ℓ

/-- The Hamming distance `d_n` on `{0,1}^n`: the number of components where the vectors differ. -/
def dist {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

/-- The (optimistic) `k`-NN classifier `f^k_{S⁺,S⁻}`: `knnPos k S⁺ S⁻ z` holds iff
`f^k_{S⁺,S⁻}(z) = 1`, i.e. iff there is `T ⊆ S⁺ ∪ S⁻` with `|T| = k` such that the majority
of the points of `T` belong to `S⁺`, and `d_n(z, y) ≤ d_n(z, w)` for all `y ∈ T` and
`w ∈ (S⁺ ∪ S⁻) \ T`. -/
def knnPos {n : ℕ} (k : ℕ) (Sp Sm : Finset (Fin n → Bool)) (z : Fin n → Bool) : Prop :=
  ∃ T : Finset (Fin n → Bool),
    T ⊆ Sp ∪ Sm ∧ T.card = k ∧
    k < 2 * (T.filter fun y => y ∈ Sp).card ∧
    ∀ y ∈ T, ∀ w ∈ (Sp ∪ Sm) \ T, dist z y ≤ dist z w

/-- `X ⊆ {1,…,n}` is a sufficient reason for `x` with respect to `f^k_{S⁺,S⁻}`: every
`y ∈ {0,1}^n` that agrees with `x` on all components of `X` is classified as `x` is. -/
def IsSufficientReason {n : ℕ} (k : ℕ) (Sp Sm : Finset (Fin n → Bool)) (x : Fin n → Bool)
    (X : Finset (Fin n)) : Prop :=
  ∀ y : Fin n → Bool, (∀ i ∈ X, y i = x i) → (knnPos k Sp Sm y ↔ knnPos k Sp Sm x)

/-- Yes-instances of `k`-Minimum Sufficient Reason({0,1}, D_H). The input requirements of the
paper are part of the predicate: `n > 0`, `|S⁺ ∪ S⁻| ≥ k`, and `ℓ > 0`. The question is whether
there is a sufficient reason `X` for `x` with respect to `f^k_{S⁺,S⁻}` with `|X| ≤ ℓ`. -/
def IsYes (k : Param) (I : Instance) : Prop :=
  0 < I.n ∧ k.val ≤ (I.pos ∪ I.neg).card ∧ 0 < I.ℓ ∧
    ∃ X : Finset (Fin I.n), X.card ≤ I.ℓ ∧ IsSufficientReason k.val I.pos I.neg I.x X

end Problem
