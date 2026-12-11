# Notes on `Problem.lean`

The problem is the one in Lemma 20 of the full version (Section 6.2, proof in Section C):
*Shapley value computation for the players of the knapsack game*. Given a knapsack game and
one of its players, the task is to compute that player's Shapley value.

## Definitions and what they formalize

| Lean | Paper |
|---|---|
| `Instance` | An input to the knapsack game: the natural numbers `b₁, …, b_ℓ` (`weights`, in order), `b_{ℓ+1} = d` (`capacity`), plus the player `p` whose Shapley value is requested (`player`). |
| `numItems` | `ℓ`. |
| `players` | The player set `[ℓ+1] = {1, …, ℓ+1}` of the knapsack game. |
| `weight I i` | `bᵢ` for `i ∈ {1, …, ℓ}` (1-indexed: `bᵢ = weights[i-1]`). |
| `nuKnap` | The valuation function `ν_knap(C) = 1` if `ℓ+1 ∈ C` and `∑_{i ∈ C∖{ℓ+1}} bᵢ ≤ d`, and `0` otherwise (Section 6.2). |
| `shapley` | `Shapley(p, ν)`, formula (1) of Section 2: `∑_{C ⊆ P∖{p}} |C|!(|P|−|C|−1)!/|P|! · (ν(C∪{p}) − ν(C))`, with `P = [ℓ+1]`, `ν = ν_knap`. Valued in `ℚ`. |
| `scaledShapley` | The integer `|P|! · Shapley(p, ν_knap) = ∑_{C ⊆ P∖{p}} |C|!(|P|−|C|−1)! · (ν(C∪{p}) − ν(C))`. The theorem `shapley_eq` checks `shapley = scaledShapley / |P|!`. |
| `bitLength` | Length of the binary representation of a natural number (1 for `0`). |
| `size` | Sum of the binary lengths of `b₁, …, b_ℓ`, `d` and `p`, plus `ℓ + 1` (one unit per list entry/separator). The paper states that the `bᵢ` and `d` are given in binary. |
| `count` | `|scaledShapley|` = `|(ℓ+1)! · Shapley(p, ν_knap)|` if `p ∈ [ℓ+1]`, and `0` otherwise. |

## Relation between `count` and the rational Shapley value

Let `n = ℓ + 1 = |P|` and let `p ∈ [ℓ+1]`.

* For the capacity player `p = ℓ+1`: `ν_knap(C) = 0` for every `C ⊆ P∖{ℓ+1}`, so every
  marginal contribution `ν(C∪{p}) − ν(C)` is `0` or `1`, and `Shapley(p) ≥ 0`.
* For an item player `p ≤ ℓ`: if `ℓ+1 ∉ C` both values are `0`; if `ℓ+1 ∈ C`, adding the
  item `p` adds `b_p ≥ 0` to the sum, so `ν(C∪{p}) ≤ ν(C)`. Every marginal contribution is
  `0` or `−1`, and `Shapley(p) ≤ 0`.

Hence the sign of the Shapley value is determined by the instance alone, and

* `Shapley(p, ν_knap) = count / (ℓ+1)!` if `p = ℓ+1`,
* `Shapley(p, ν_knap) = − count / (ℓ+1)!` if `1 ≤ p ≤ ℓ`,

and conversely `count = |(ℓ+1)! · Shapley(p, ν_knap)|`. Both directions are computable in
polynomial time in `size`: `(ℓ+1)!` has `O(ℓ log ℓ)` bits and `ℓ ≤ size`.

## Modeling choices

1. **Typo in the valuation function.** Section 6.2 writes the condition as
   `∑_{i ∈ C∖{ℓ}} bᵢ ≤ d`. Read literally (with `b_{ℓ+1} = d` included in the sum and `b_ℓ`
   excluded) this does not describe a knapsack game, and it contradicts Equation (11) in the
   proof of Lemma 20, which states that for `C ⊆ [ℓ]`,
   `ν_knap(C ∪ {ℓ+1}) = 1` iff `∑_{i∈C} bᵢ ≤ d`. We use `C∖{ℓ+1}`, which is what Equation (11)
   requires.
2. **The player is part of the input.** "Shapley value computation for the players of the
   knapsack game" is read as: given the game (`b₁, …, b_ℓ; d`) and a player `p ∈ [ℓ+1]`,
   compute `Shapley(p, ν_knap)`. Any player may be asked for, not only `ℓ+1`.
3. **Player numbering.** Players are numbered `1, …, ℓ+1` as in the paper; `ℓ+1` is the
   capacity player. An instance with `player ∉ [1, ℓ+1]` is not a valid input, and `count`
   is `0` on it.
4. **Encoding of the rational value.** `count` is the absolute value of `(ℓ+1)! · Shapley`,
   which is an integer by formula (1); the sign is recovered from whether `p = ℓ+1`, as
   explained above.
5. **Size.** Numbers (`bᵢ`, `d`) are counted in binary, as the paper states. The player
   index is also counted in binary, and the list contributes one unit per entry plus one.
   The empty item list (`ℓ = 0`) is allowed; the game then has the single player `1`.
6. **Weights may be `0`.** The paper says "natural numbers"; `0` is allowed.
