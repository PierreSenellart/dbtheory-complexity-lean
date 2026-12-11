# Notes on Spec.lean

## What changed from the previous statement

The previous statement (in `previous/`) was rejected by the lint of the encoding
(`scripts/EncodingLint.lean`). Its encoding writes each set `X ⊆ Fin n` as its characteristic
vector `List.ofFn fun j => decide (j ∈ X)`. That computes membership tests (`decide`), which
the lint does not count as writing the instance down. It also reports the sets as unused,
because only membership in them is read, not their underlying multisets.

**The encoding `Spec.enc` is unchanged.** `charVec`, `rawEntry`, `rawInstance`, `encRawEntry`,
`encRawInstance`, `enc`, and the proofs of `enc_length_le` and `size_le_enc` are word for word
those of the previous statement. Removing the fault does not require changing the encoding. Instead, the statement now
takes the second way that `scripts/check.sh` allows: it adds a computable decoder `Spec.dec` with
`Spec.dec_enc : ∀ i, Spec.dec (Spec.enc i) = some i`, and both sides pass the lint of running
time (`scripts/EncodingTimeLint.lean`).

Two additions were needed for that:

1. **The decoder** (`Spec.dec` and its helpers, described below).
2. **A size bound for the encoder**, `Spec.Bound.n_le_size : ∀ I, I.n ≤ Problem.size I`. On
   the encoder side, the lint of running time requires the length `n` passed to `charVec`
   (which runs `List.ofFn` over `Fin n`) to be a count. `I.n` is a field of the instance, not a
   length, so the lint cannot see that it is a count by itself. The theorem bounds it by
   `Problem.size I`, which the lint does treat as a count. It holds because `Problem.size`
   starts with the summand `I.n`.

`Coding.Budget` is not used: every recursion in the decoder is structural, and the lint accepts
all of them (`RECOK`).

## The encoding `Spec.enc`

`Spec.enc : Problem.Instance ↪ List Bool` works in two steps.

1. **Raw form** (`Spec.rawInstance`). An instance `⟨n, entries⟩` becomes the pair
   `(n, entries.map rawEntry)`. Each entry `(X, Y, bound, num, den)`, where `bound` is the
   integer `2^c`, becomes the 5-tuple
   `(charVec X, charVec Y, bound, num, den)`. Here `charVec X` is the characteristic vector of
   `X ⊆ Fin n`: the list of `n` Booleans whose `j`-th entry is `decide (j ∈ X)`.
2. **Bit string** (`Spec.encRawInstance`). The raw form is encoded with the library's
   encodings, which are the ones its machine model works with:
   `encPair encUnary (encList (encPair encBits (encPair encBits (encPair encNat (encPair encNat encNat)))))`.
   - `n` is written in unary (`encUnary`: `n` ones) and framed. A frame writes each bit `b` as
     `true, b` and ends with `false`.
   - The list of entries is written with `encList`, which frames each encoded entry and
     concatenates the frames.
   - Inside an entry, the two characteristic vectors are written as themselves (`encBits`).
     `bound`, `num` and `den` are written in little-endian binary (`encNat`, i.e. `Nat.bits`).
     The components form a right-nested tuple built with `encPair`, so every component except
     the last is framed.

The input order of the entries is kept, because the `i`-th entry is the `i`-th coordinate of
`δ̂` and the `i`-th constraint of `DC`.

Injectivity comes from three facts:
- `charVec` is injective, because `List.ofFn` is injective and a finset is determined by its
  membership predicate.
- `rawEntry` is injective on `Entry n`.
- `encPair` and `encList` are embeddings.

Once the first components agree, the dependent index `n` is equal, so the two entry lists can be
compared.

## The decoder `Spec.dec`

`Spec.dec : List Bool → Option Problem.Instance` is a computable definition built from three
structural recursions on the input word and some non-recursive steps:

- `Spec.frames w` cuts a concatenation of framed words into the list of those words. For
  `true :: b :: v` it puts `b` in front of the first word read from `v`. For `false :: v` it
  starts a new word. Otherwise it stops. `frames (frame w ++ r) = w :: frames r`, so
  `frames (encList e l) = l.map e`.
- `Spec.splitFrame w` returns the framed word at the start of `w` and the rest:
  `splitFrame (frame w ++ r) = (w, r)`.
- `Spec.ofBitsList` reads a little-endian binary number (`Nat.bit b (ofBitsList l)`). It
  inverts `Nat.bits`.
- `Spec.setOfCharVec n v` is the set of `j : Fin n` such that `v.getD j false = true`. It
  inverts `charVec`.
- `Spec.decodeEntry n w` cuts off four framed words with `splitFrame`: the characteristic
  vectors of `X` and `Y`, then `bound` and `num` in binary. It reads the rest as `den` in
  binary.
- `Spec.dec w` cuts `w` into framed words. If there are none, it returns `none`. Otherwise it
  takes `n` to be the length of the first word (the unary `n`) and decodes every following
  word as an entry over `Fin n`.

The decoder does not validate its input. On a word that is not a code it still returns some
instance, or `none` when the word has no framed word, but it never fails to terminate. The
statement only needs `Spec.dec_enc`, and it is proved in full.

On running time, as the lint sees it:
- the three recursions use the result of their recursive call once, under constructors;
- `Finset.univ` over `Fin n` in `setOfCharVec` is bounded by `n`, which in `dec` is the length
  of a word of the input, so a count;
- all other functions are known to the lint.

## Choices and why

- **`n` in unary.** `Problem.size` counts `n` in unary, so `n` must take at least about `n`
  bits for `size ≤ poly(|enc|)` to hold. A binary `n` would be exponentially too short when
  there are few constraints. It also makes `n` easy to read back, as the length of the first
  framed word.
- **Sets as characteristic vectors.** `Problem.size` charges `(|X| + |Y|)·⌈log₂(n+1)⌉` for
  listing the elements. A characteristic vector costs `n` bits, which is polynomially related
  because `n` is already part of the size and `|X| ≤ n`. With this layout:
  - a subset of `Fin n` is a word of fixed length `n`, and membership `j ∈ X` is read from bit `j`;
  - each set has exactly one representation;
  - no ordering or deduplication of element lists is needed.
- **Numbers in binary.** `bound = 2^c`, `num` and `den` are written in binary, matching the
  `Nat.size` charges in `Problem.size` (`(Nat.bits m).length = Nat.size m`).
- **No well-formedness filtering.** Every value of `Problem.Instance` gets a code, including
  values that are not well-formed (for example `X ⊄ Y`, `bound = 0`, `den = 0`, or repeated
  constraints). Well-formedness is part of `Problem.IsYes`, so it is a property of the
  instance, not of the encoding.
- **Library combinators.** The encoding is built only from `encUnary`, `encBits`, `encNat`,
  `encPair` and `encList`, as the library's manual recommends. No new bit-level format is
  introduced. The decoder uses its own small recursions (`frames`, `splitFrame`, `ofBitsList`)
  rather than the library's `unframe`/`dropFrame`, because the lint of running time accepts
  only the library functions it lists, and those are not among them.

## Polynomial relation with `Problem.size`

Write `t_e` for the contribution of entry `e` to `Problem.size` (`Spec.entrySize`). Its
contribution to the length of the code is `ℓ_e = 2·(4n + 2·(|bound|₂ + |num|₂) + |den|₂ + 4) + 1`
(`Spec.entryLen_eq`), where `|m|₂ = Nat.size m`. The total length is then
`|enc I| = 2n + 1 + Σ_e ℓ_e` (`Spec.length_enc`).

- `enc_length_le` uses `c = 13`, `d = 2`. Each entry satisfies `ℓ_e ≤ 11·(n+1)·t_e`, since
  `t_e ≥ 1`. So `|enc I| ≤ 2n + 1 + 11·(n+1)·Σ t_e ≤ 13·(size + 1)²`.
- `size_le_enc` uses `c = 2`, `d = 2`. Each entry satisfies `t_e ≤ (n+1)·ℓ_e`, because
  `|X|, |Y| ≤ n` and `Nat.size n ≤ n`. So `size ≤ n + (n+1)·Σ ℓ_e ≤ 2·(|enc I| + 1)²`.

## `MainStatement`

`MainStatement` is the definition given in the task, word for word. With
`open Cslib.Complexity`:
- `NP` is `Cslib.Complexity.NP`, defined by polynomial-time verifiers on the encoding
  `Spec.enc`.
- `NPHard` is `Cslib.Complexity.NPHard`: hardness of a set of instances under polynomial-time
  many-one reductions from every `NP` problem under any encoding.

`Spec.lean` imports the two library modules that define them
(`CslibFrontier.Computability.Complexity.Classes.NP` and
`CslibFrontier.Computability.Complexity.Reduction`). It also imports the module with
`length_encList` (`…MultiTape.Encodings.Length`). It does not import `Coding`, which it does not
use.
