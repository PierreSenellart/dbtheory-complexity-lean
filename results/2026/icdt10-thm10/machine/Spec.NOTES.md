# Notes on `Spec.lean`: Theorem 10 (Schedulability is NP-complete)

`MainStatement` is `Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes i}`: the set of
yes-instances of `Schedulability` (as defined in `Problem.lean`) is in `NP` and is
NP-hard under polynomial-time many-one reductions, with instances encoded by `Spec.enc`.

## The encoding `Spec.enc`

`enc` is built only from the library's standard bit-string encodings in
`Turing.MultiTapeTM` (`encPair`, `encList`, `encBool`, `encNat`, all based on `frame`, which
doubles each bit as `true, b` and ends with `false`):

| Data | Encoding |
|---|---|
| object `n : ℕ` | `encNat n = n.bits`: binary, least significant bit first, no leading zeros (`0` ↦ empty word) |
| operation type | one bit: `true` for `W`, `false` for `R` (`encBool`) |
| operation `o` | `encPair encBool encNat (type(o) = W, obj(o))` = `frame [isWrite] ++ obj.bits` |
| transaction (a list of operations) | `encList encOp`: concatenation of the framed operation encodings |
| transaction set (a list of transactions) | `encList (encList encOp)` |
| instance `(T, k)` | `encPair (encList (encList encOp)) encNat (T, k)` = `frame (encoded T) ++ k.bits` |

Technically, `typeBit : OpType → Bool` maps an operation type to its bit by case analysis
(`R ↦ false`, `W ↦ true`; `bitType` is its inverse), `opEquiv : Operation ≃ Bool × ℕ` and `instEquiv : Instance ≃ List Transaction × ℕ`
reshape the structures of `Problem.lean` into products, and `enc` is the composition
(`Function.Embedding.trans`) of `instEquiv` with the library encoding of the product.
Injectivity comes from the library's embeddings; `enc` is computable (it is compiled by the
check script, and can be `#eval`ed).

## Choices

- **Library encodings.** Using the standard `encPair`/`encList`/`encNat` compositions (rather
  than a bespoke bit format) matches the conventions of the library's other NP-completeness
  statements and keeps the encoding unambiguous: every component is self-delimiting through
  framing, except the last component of a pair, which extends to the end of the word.
- **Numbers in binary.** Object names and the bound `k` are encoded in binary, as in
  `Problem.size` (which counts their binary length). In particular `k` is not given in unary.
- **Operation type as one bit.** `W ↦ true`, `R ↦ false`.
- **Order of components.** The instance is encoded as (transactions, `k`), following the field
  order of `Problem.Instance`; the transaction list is framed, `k` comes last.
- **List order is kept.** The transaction set is encoded as the list given in the instance (the
  list position being the transaction id, see Problem.NOTES.md), and each transaction as its
  operation sequence in order. Nothing is sorted or deduplicated, so the encoding is injective
  on `Problem.Instance` as required by the type `Problem.Instance ↪ List Bool`. Instances that
  are not well-formed (a transaction repeating an operation) are encoded like any other; they
  are no-instances by `Problem.IsYes`.

## Changes from the previous statement

The previous statement was rejected by the lint of the encoding (scripts/EncodingLint.lean):
`opEquiv` computed the type bit as `decide (o.type = W)`, a function that the lint does not
accept, and so the field `o.type` was not counted as written down. The type bit is now computed
by the case analysis `typeBit` (`R ↦ false`, `W ↦ true`), and the inverse direction uses the
case analysis `bitType` instead of an `if`. These functions are equal to the previous ones, so
the bit strings produced by `enc` are exactly those of the previous statement: the encoding
itself is unchanged, and the lengths and bounds below are unchanged. The lint accepts the new
`enc` (it only writes the instance down), so no decoder `Spec.dec` is given.

## Size bounds

The exact encoded length is (`Spec.length_enc`)

    |enc I| = 2 · Σ_{t ∈ T} (2 · Σ_{o ∈ t} (7 + 2·size(obj o)) + 1) + 1 + size(k)

where `size n = Nat.size n` is the number of binary digits of `n` (`0` for `n = 0`). Since
`Nat.size n ≤ bitLength n ≤ Nat.size n + 1`, comparing term by term with `Problem.size`
gives the linear bounds

- `|enc I| ≤ 29 · size I` (`Spec.length_enc_le_size`), hence `enc_length_le` with `c = 29`, `d = 1`;
- `size I ≤ |enc I| + 1` (`Spec.size_le_length_enc`), hence `size_le_enc` with `c = 1`, `d = 1`.

Both are proved in full; the only axioms used are `propext`, `Classical.choice` and
`Quot.sound`. `MainStatement` is stated, neither proved nor assumed.
