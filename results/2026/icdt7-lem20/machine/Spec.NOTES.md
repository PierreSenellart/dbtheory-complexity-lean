# Notes on `Spec.lean`

`Spec.lean` states Lemma 20 of the full version (“Shapley value computation for the players of
the knapsack game is FP^#P-hard”) with the cslib-frontier library. The problem itself
(`Problem.Instance`, `Problem.size`, `Problem.count`) is fixed by `Problem.lean`; see
`Problem.NOTES.md` for how `count` determines the rational Shapley value and is determined by it
(`Shapley = count / (ℓ+1)!` for the capacity player `p = ℓ+1`, `Shapley = −count / (ℓ+1)!` for an
item player `1 ≤ p ≤ ℓ`, both computable in polynomial time).

## The encoding `Spec.enc`

An instance `I = (weights = [b₁, …, b_ℓ], capacity = d, player = p)` is first mapped to the
triple `(weights, (capacity, player)) : List ℕ × ℕ × ℕ` (`Spec.toTriple`, injective), which is
then encoded with the library's standard encoders from
`Turing.MultiTapeTM` (`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings`):

    enc I = encPair (encList encNat) (encPair encNat encNat) (b₁…b_ℓ, (d, p))
          = frame (frame(bits b₁) ++ … ++ frame(bits b_ℓ)) ++ frame(bits d) ++ bits p

where

* `encNat n = Nat.bits n`: the binary digits of `n`, least significant first, with no leading
  zero; `0` is encoded by the empty word, so `(encNat n).length = Nat.size n`;
* `frame w`: each bit `b` of `w` written as `true, b`, followed by a terminating `false`
  (length `2|w| + 1`); this makes the components self-delimiting;
* `encList enc`: the concatenation of the framed codes of the elements;
* `encPair enc₁ enc₂ (x, y) = frame (enc₁ x) ++ enc₂ y`.

Its exact length (`Spec.length_enc`) is

    |enc I| = 2 · Σᵢ (2 · size bᵢ + 1) + 1 + 2 · size d + 1 + size p.

`enc` is injective because `toTriple` is and the library encoders are embeddings; it is a
computable definition (checked by `scripts/CheckSpec.lean`, which compiles a use of it).

### Choices

1. **Library encoders.** The encoding is built from `encPair`, `encList` and `encNat`, the
   standard encodings of the library, which come with polynomial-time decoders and projection
   machines. This is the encoding a reader of the library expects for “a list of numbers in
   binary, a number in binary, a number in binary”.
2. **Binary numbers.** The weights `bᵢ` and the capacity `d` are in binary, as the paper states
   (“natural numbers b₁, …, b_ℓ and b_{ℓ+1} = d given in binary”). The player index `p` is also
   in binary, matching `Problem.size`; it could equally be given in unary (`p ≤ ℓ+1` for valid
   instances), and the two choices are polynomially equivalent on valid instances, but binary
   keeps the encoding polynomially related to `Problem.size` on all instances, including those
   with `p > ℓ+1`.
3. **Component order.** Weights, then capacity, then player, the order of the fields of
   `Problem.Instance`. The order has no effect on the statement beyond polynomial-time
   re-encoding.
4. **All instances are encoded**, including invalid ones (`p ∉ [1, ℓ+1]`), on which
   `Problem.count` is `0`; there is no separate validity predicate.
5. **Words that are not codes.** Words outside the image of `enc` are not instances; in the
   statement, `bitGraph Spec.enc Problem.count` contains only codes `encPair enc encNat (I, j)` with
   bit `j` of `count I` equal to `1`, so the oracle answers “no” on every other word.

## Size bounds

* `Spec.enc_length_le` (with `c = 4`, `d = 1`): `|enc I| ≤ 4 · (size I + 1)`, since
  `Nat.size n ≤ bitLength n` and each list entry costs `4 · size bᵢ + 2` bits of the code against
  `bitLength bᵢ + 1` units of `size`.
* `Spec.size_le_enc` (with `c = 3`, `d = 1`): `size I ≤ 3 · (|enc I| + 1)`, since
  `bitLength n ≤ Nat.size n + 1` and every list entry contributes at least one bit to the code.

So the encoding length and `Problem.size` are linearly related.

## The statement

`MainStatement` is, verbatim as required,

    Cslib.Complexity.HardUnder
      (fun enc f g => Cslib.Complexity.ComputableInPolyTimeWithOracle
         (Cslib.Complexity.bitGraph Spec.enc g) f enc Turing.MultiTapeTM.encNat)
      @Cslib.Complexity.SharpP Problem.count

It says: for every type `α`, every encoding `enc : α ↪ List Bool` and every `f ∈ #P` (with
respect to `enc`), `f` is computable by a deterministic polynomial-time oracle program (input
encoded by `enc`, output in binary by `encNat`) querying the language of codes `(I, j)`, with
`I` encoded by `Spec.enc` and `j` by `encNat`, such that bit `j` of `Problem.count I` is `1`.
This is FP^#P-hardness of computing `count` under polynomial-time Turing reductions, i.e. of
computing the Shapley value up to the polynomial-time transformation described in
`Problem.NOTES.md`. It is stated, not proved, and not assumed anywhere.
