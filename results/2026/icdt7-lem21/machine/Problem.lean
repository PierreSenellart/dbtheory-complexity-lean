import Mathlib

/-!
# Shapley value of a player in the positive CNF game

A positive CNF formula `ϕ = D₁ ∧ … ∧ D_ℓ` over the variables `X₁, …, X_m` has
clauses `Dᵢ = X_{j₁} ∨ … ∨ X_{j_{rᵢ}}` consisting of positive literals only.
The positive CNF game has player set `[m] = {1, …, m}` and valuation
`ν_CNF(C) = 1` if the assignment `α[C]` (variables in `C` true, all others false)
models `ϕ`, and `ν_CNF(C) = 0` otherwise.  The Shapley value of a player `p ∈ [m]` is
`Shapley(p, ν) = ∑_{C ⊆ [m] \ {p}} |C|! (m - |C| - 1)! / m! · (ν(C ∪ {p}) - ν(C))`.

The natural number `count` below is `m! · Shapley(p, ν_CNF)`.
-/

namespace Problem

/-- An instance: the number `m` of variables (variables are `X₁, …, X_m`), the
clauses of the positive CNF formula, each clause given as the list of the indices
`j` of the variables `X_j` occurring in it, and the player `p` whose Shapley
value is asked for. -/
structure Instance : Type where
  numVars : ℕ
  clauses : List (List ℕ)
  player : ℕ
  deriving DecidableEq

/-- The variable set / player set `[m] = {1, …, m}`. -/
def players (I : Instance) : Finset ℕ := Finset.Icc 1 I.numVars

/-- The instance is well formed: the player belongs to `[m]` and every variable
occurring in a clause belongs to `[m]`. -/
def WellFormed (I : Instance) : Prop :=
  I.player ∈ players I ∧ ∀ D ∈ I.clauses, ∀ j ∈ D, j ∈ players I

/-- `α[C] ⊨ ϕ`: the assignment making exactly the variables with index in `C` true
satisfies every (positive) clause, i.e. every clause contains a variable of `C`. -/
def Models (I : Instance) (C : Finset ℕ) : Prop :=
  ∀ D ∈ I.clauses, ∃ j ∈ D, j ∈ C

instance (I : Instance) (C : Finset ℕ) : Decidable (Models I C) := by
  unfold Models; infer_instance

instance (I : Instance) : Decidable (WellFormed I) := by
  unfold WellFormed; infer_instance

/-- The valuation `ν_CNF(C)`: `1` if `α[C] ⊨ ϕ`, `0` otherwise. -/
def nu (I : Instance) (C : Finset ℕ) : ℤ :=
  if Models I C then 1 else 0

/-- `m! · Shapley(p, ν_CNF)`, i.e. the sum over coalitions `C ⊆ [m] \ {p}` of
`|C|! (m - |C| - 1)! · (ν_CNF(C ∪ {p}) - ν_CNF(C))`, as an integer. -/
def scaledShapley (I : Instance) : ℤ :=
  ∑ C ∈ ((players I).erase I.player).powerset,
    ((C.card).factorial * (I.numVars - C.card - 1).factorial : ℕ) *
      (nu I (insert I.player C) - nu I C)

/-- The number asked for: `m! · Shapley(p, ν_CNF)` for a well-formed instance, and
`0` for an instance that is not well formed.  (For a well-formed instance the
integer `scaledShapley` is nonnegative, since `ν_CNF` is monotone.) -/
def count (I : Instance) : ℕ :=
  if WellFormed I then (scaledShapley I).toNat else 0

/-- Size of an instance: the number `m` of variables (the variable set
`X₁, …, X_m` is part of the formula, so `m` counts in unary), the binary length of
the player index, and for each clause one unit plus, for each of its variables,
one unit and the binary length of its index. -/
def size (I : Instance) : ℕ :=
  I.numVars + Nat.size I.player +
    (I.clauses.map (fun D => 1 + (D.map (fun j => Nat.size j + 1)).sum)).sum

end Problem
