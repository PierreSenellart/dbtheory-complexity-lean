# Notes on `Spec.lean`

`Spec.lean` states Lemma 20 of the full version (“Shapley value computation for the players of
the knapsack game is FP^#P-hard”) on finite structures, for the concrete problem
`Problem.count` of `Problem.lean`:

```lean
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
```

Every `#P` problem reduces to the restricted problem by a one-call reduction (one call
to the problem, followed by post-processing). `MainStatement` is neither proved nor assumed.
Everything else (`encoding_size`, `faithful`, `decoding`) is proved, with no `sorry`, and
depends only on `propext`, `Classical.choice` and `Quot.sound`.

## The number that is computed

The rational Shapley value is represented by `Problem.count I = |(ℓ+1)! · Shapley(p, ν_knap)|`
(`0` when `p ∉ [ℓ+1]`). `Problem.NOTES.md` gives the transformation in both directions, and
both directions take polynomial time: the sign is `+` for `p = ℓ+1` and `−` for `p ≤ ℓ`. A
transformation therefore exists, and no report is needed on this point.

## Vocabulary `Spec.L = FirstOrder.Language.knapsackGame` (prefix `kg`)

| Symbol | Arity | Meaning |
|---|---|---|
| `player` | 1 | the element is a player of the game |
| `posn` | 1 | the element is a bit position |
| `bit` | 2 | `bit x q`: the number `b_x` carried by the player `x` has bit 1 at position `q` |
| `le` | 2 | a linear order; on the players it gives their numbers `1, …, ℓ+1`, on the positions their place values |
| `chosen` | 1 | a marked set; its size is the number of the requested player |

Choices:

* **One number per player, the capacity included.** The paper writes the input as
  `b₁, …, b_ℓ` and `b_{ℓ+1} = d`, and player `ℓ+1` is the capacity player. The vocabulary
  follows this: every player carries a binary number, and the **last player in the order**
  is the capacity player, whose number is `d`. No separate symbol marks the capacity or the
  capacity player.
* **The players are numbered by the order.** A player's number is one more than the number of
  players strictly below it (`Spec.playerIndex`). This numbering fixes which element is
  player `i`, which matters because both the requested player and the capacity player are
  given by their numbers.
* **Numbers in binary.** `b_i` and `d` are counted in binary in `Problem.size`, so they can
  be exponential in the size, and a unary encoding would break `card_le`. They are written
  on bit positions, as in the library's `binWeights` vocabulary for Knapsack. The value is
  read by the library's `binNum` (`∑ 2^rank` over the positions whose bit is set, the rank of
  a position being the number of positions strictly below it). `binNum` is defined on every
  structure, and so is `Spec.num`.
* **The requested player in unary, after capping.** The player index `p` is a number that
  `Problem.size` counts in binary (`bitLength p`), so `p` itself may be exponential in the
  size. The encoder first replaces `p` by `cappedPlayer I = min p (ℓ+2)`. This does not
  change the answer: for `p ≤ ℓ+1` the value is unchanged, and every `p ≥ ℓ+2` gives
  `ℓ+2`, which is still not a player, so the count stays `0`. The capped number is
  at most `ℓ+2 ≤ size + 1` and is written in unary as the size of the marked set `chosen`.
  The value `p = 0`, which is not a player, gives an empty marked set.

## The problem on structures (`Spec.problem`, count `Spec.count`)

On a structure `A`:

* `numPlayers A = |{x | player x}|`, `playerIndex x = 1 + |{players strictly below x}|`,
  `num x = binNum le posn (bit x)`, and `requested A = |{x | chosen x}|`;
* `IsCapacity c`: `c` is a player and `playerIndex c = numPlayers A`, i.e. `c` is the last
  player;
* `nuKnap C` (for `C : Set A`) is `1` if some `c ∈ C` is the capacity player and
  `∑_{x ∈ C∖{c}} num x ≤ num c`, and `0` otherwise. This is `ν_knap`, with the reading of
  the valuation function fixed in `Problem.NOTES.md` (the sum is over `C ∖ {ℓ+1}`);
* `scaledShapley p = ∑_{C ⊆ players ∖ {p}} |C|!·(n−|C|−1)!·(ν(C∪{p}) − ν(C))` with
  `n = numPlayers A`. This is formula (1) of the paper multiplied by `n!`, as in
  `Problem.scaledShapley`;
* `count A = ∑ᶠ_{p player, playerIndex p = requested A} |scaledShapley p|`.

The definition is total on all structures, so isomorphism invariance can be proved
(`Spec.count_eq`) by transporting each ingredient. Two choices make it total:

* The requested player is handled by a sum over “the players whose number is the size of the
  marked set”, not by choosing one. On a well-formed structure (linear order) there is at most
  one such player, and there is none exactly when the requested number is not in `[1, n]`. In
  that case the count is `0`, as `Problem.count` is for `p ∉ [ℓ+1]`.
* The sums are `finsum`s over sets. On finite structures, the only ones the library reads,
  they are finite sums.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

The first-order sentence is the conjunction of:

1. `le` is a linear order (reflexive, transitive, antisymmetric, total);
2. there is at least one player;
3. every element is exactly one of a player and a bit position: `player x ↔ ¬ posn x`;
4. bits relate players to positions: `bit x y → player x ∧ posn y`.

`Spec.realize_wfSentence` restates it as a Lean proposition. Conditions 1 and 2 are what the
decoder needs: the numbering of the players and the capacity player require a linear order,
and an instance always has at least the capacity player. Conditions 3 and 4 are typing
constraints that every encoded structure satisfies. The decoder does not need them, but they
exclude structures that mix the two sorts.

The sentence deliberately does **not** require the following, although encoded structures
satisfy all of them:
* the players to come before the positions in the order;
* the marked set to be an initial segment of the order, or to lie among the players;
* the bit lengths to be bounded by anything.

A well-formed structure with any of these features is still decoded to a concrete instance with
the same count (see the decoder below). So the restriction excludes no structure that has a
meaning as an instance.

`problem.restrict wfSentence` is `count` on structures satisfying the sentence and `0` on the
others.

## The encoding (`Spec.encoding`)

For `I = (b₁, …, b_ℓ; d; p)`:

* universe `Fin (ℓ + 1 + size I)`, where `size I = Problem.size I`;
* elements `0, …, ℓ` are the players. Element `j` is player `j+1` and carries
  `bnum I (j+1)`, which is `b_{j+1}` for `j < ℓ` and `d` for `j = ℓ`, so element `ℓ` is the
  capacity player;
* elements `ℓ+1+q` for `q < size I` are the bit positions `q`, which have place value `2^q`;
* `bit j (ℓ+1+q)` holds iff `Nat.testBit (bnum I (j+1)) q`;
* `le` is the order of `Fin` (by index);
* `chosen x` iff `x < min p (ℓ+2)`: the first `min p (ℓ+2)` elements are marked. The universe
  has at least `ℓ + 4` elements, because `size ≥ 3`, so the marked set has exactly that size.
  If `min p (ℓ+2) = ℓ+2`, it contains all the players and the first position.

The positions are enough: every `b_i` and `d` is `< 2^{Nat.size} ≤ 2^{bitLength} ≤ 2^{size}`.
The number of positions is `size I`, so that the universe size is a simple expression in the
declared size.

* `size = Problem.size` (`Spec.encoding_size`, which holds by `rfl`).
* `card_le`: `|U| = ℓ + 1 + size ≤ 2·(size+1)`, since `ℓ + 1 ≤ size`.
* `le_card`: `size ≤ |U| + 1`.

`relBool` is a plain computable `def` (checked by `scripts/CheckSpec.lean`).

**Faithfulness** (`Spec.faithful`). Encoded structures satisfy `wfSentence`
(`Spec.Enc.realize_wf`), and they *match* their instance (`Spec.Enc.matches_encoding`). The
general theorem `Spec.count_eq_of_matches` says that a finite structure matching `I` has count
`Problem.count I`. A structure matches `I` when:
* its order is linear;
* it has `ℓ+1` players;
* the player numbered `i` carries `bnum I i`;
* `min (requested A) (ℓ+2) = min p (ℓ+2)`.

## The decoding (`Spec.decoding`, decoder `Spec.decode`)

On a presented structure `S`:

* if the presented `le` is linear and there are `n ≥ 1` players, `decode` returns:
  * the weights `numAt 1, …, numAt (n−1)`;
  * the capacity `numAt n`;
  * the player `|chosen|`.

  Here `numAt i` is the sum of the binary numbers of the players numbered `i`. Under a linear
  order there is exactly one such player for each `i ∈ [1, n]`. All quantities are computed
  with `Finset` filters and cardinalities over `Fin S.card`.
* otherwise it returns `none`. Such structures are not well-formed, since they violate
  conditions 1 or 2.

`sound` holds because the decoded instance is matched by the structure, which gives the same
`count_eq_of_matches`. `total` holds because conditions 1 and 2 of `wfSentence` are exactly
the decoder's test. The decoder is a computable `def`.

## Testing

Six instances were encoded, presented as `FinPresentation`s, decoded, and compared at
runtime. These were scratch checks, outside the repository. In each case the decoder
returned the instance with `p` capped at `ℓ+2`, and the counts agreed. Example: weights
`[3, 5, 2]`, `d = 6`, capacity player `4` gives `14 = 3!·1 + 1!2!·3 + 2!1!·1`. Example: the
request `p = 9` was decoded to `5` and gave count `0`.
