import Mathlib

/-!
# Shapley value computation for the players of the knapsack game

Lemma 20 of Standke, Tziavelis, Gatterbauer, Kimelfeld (full version, Section 6.2 / C).

The knapsack game: for natural numbers `b₁, …, b_ℓ` and `b_{ℓ+1} = d` given in binary,
the game has player set `[ℓ+1] = {1, …, ℓ+1}` and valuation function

  `ν_knap(C) = 1` if `ℓ+1 ∈ C` and `∑_{i ∈ C \ {ℓ+1}} bᵢ ≤ d`, and `0` otherwise.

The problem: given such a game and a player `p ∈ [ℓ+1]`, compute the Shapley value

  `Shapley(p, ν) = ∑_{C ⊆ P \ {p}} |C|! (|P| - |C| - 1)! / |P|! · (ν(C ∪ {p}) - ν(C))`.

`count` returns the natural number `| |P|! · Shapley(p, ν_knap) |`, see `Problem.NOTES.md`.
-/

namespace Problem

/-- An instance: the item weights `b₁, …, b_ℓ` (the list `weights`, in order), the knapsack
capacity `d`, and the player `p` (players are numbered `1, …, ℓ+1`, as in the paper;
player `ℓ+1` is the capacity player). -/
structure Instance where
  weights : List ℕ
  capacity : ℕ
  player : ℕ
  deriving DecidableEq, Repr

/-- `ℓ`, the number of items. -/
def numItems (I : Instance) : ℕ := I.weights.length

/-- The player set `P = [ℓ+1] = {1, …, ℓ+1}`. -/
def players (I : Instance) : Finset ℕ := Finset.Icc 1 (numItems I + 1)

/-- The weight `bᵢ` of item `i ∈ {1, …, ℓ}` (1-indexed). -/
def weight (I : Instance) (i : ℕ) : ℕ := I.weights.getD (i - 1) 0

/-- The valuation function `ν_knap` of the knapsack game:
`ν_knap(C) = 1` if `ℓ+1 ∈ C` and `∑_{i ∈ C \ {ℓ+1}} bᵢ ≤ d`, and `0` otherwise. -/
def nuKnap (I : Instance) (C : Finset ℕ) : ℤ :=
  if numItems I + 1 ∈ C ∧ (∑ i ∈ C.erase (numItems I + 1), weight I i) ≤ I.capacity then 1
  else 0

/-- The Shapley value `Shapley(p, ν_knap)` of player `p` in the knapsack game, as given by
formula (1) of the paper:
`∑_{C ⊆ P \ {p}} |C|! (|P| - |C| - 1)! / |P|! · (ν(C ∪ {p}) - ν(C))`. -/
def shapley (I : Instance) : ℚ :=
  ∑ C ∈ ((players I).erase I.player).powerset,
    ((C.card.factorial * ((players I).card - C.card - 1).factorial : ℕ) : ℚ)
      / ((players I).card.factorial : ℚ)
      * ((nuKnap I (insert I.player C) - nuKnap I C : ℤ) : ℚ)

/-- The integer `|P|! · Shapley(p, ν_knap)`:
`∑_{C ⊆ P \ {p}} |C|! (|P| - |C| - 1)! · (ν(C ∪ {p}) - ν(C))`. -/
def scaledShapley (I : Instance) : ℤ :=
  ∑ C ∈ ((players I).erase I.player).powerset,
    ((C.card.factorial * ((players I).card - C.card - 1).factorial : ℕ) : ℤ)
      * (nuKnap I (insert I.player C) - nuKnap I C)

/-- `scaledShapley` is `|P|!` times the Shapley value. -/
theorem shapley_eq (I : Instance) :
    shapley I = (scaledShapley I : ℚ) / ((players I).card.factorial : ℚ) := by
  unfold shapley scaledShapley
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun C _ => ?_
  ring

/-- Length of the binary representation of a natural number (`0` has length `1`). -/
def bitLength (n : ℕ) : ℕ := max 1 (Nat.size n)

/-- Size of an instance: the binary lengths of `b₁, …, b_ℓ`, of `d` and of the player index,
plus `ℓ + 1` for the separators of the list. -/
def size (I : Instance) : ℕ :=
  (I.weights.map bitLength).sum + I.weights.length + 1 + bitLength I.capacity
    + bitLength I.player

/-- The number asked for: `| (ℓ+1)! · Shapley(p, ν_knap) |` when `p ∈ [ℓ+1]`,
and `0` when `p` is not a player. -/
def count (I : Instance) : ℕ :=
  if I.player ∈ players I then (scaledShapley I).natAbs else 0

end Problem
