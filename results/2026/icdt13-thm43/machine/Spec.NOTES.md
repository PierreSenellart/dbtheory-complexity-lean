# Notes on `Spec.lean`

`Spec.lean` states Theorem 4.3 of *Complexity of Evaluating GQL Queries* (Figueira, Lin,
Peterfreund), restrictor-free case, with the complexity classes of cslib-frontier:

```lean
open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NL Spec.enc) ∧
  (∃ q, LogSpaceHard NL Spec.enc {i | Problem.IsYes q i})
```

- `NL` is `Cslib.Complexity.NL`: the problems decided by one nondeterministic finite-state
  multi-tape Turing machine with a binary alphabet within work space `c * (log₂ n + 1)`, where
  `n` is the length of the encoded instance. Every branch must halt.
- `LogSpaceHard NL` is hardness under logspace many-one reductions
  (`Cslib.Complexity.LogSpaceReducible`). It applies to every problem in `NL`, whatever the
  encoding of that problem's instances.

The first conjunct is membership for every fixed part `q = (M, Q)`, and the second is
hardness for some `q`. Together they give NL-completeness as stated in the paper. Only the
encoding of the measured part, a property graph (`Problem.Instance`), appears in the
statement. The fixed part `q` is not encoded, because it is not part of the input of the
decision problem.

## The encoding `Spec.enc`

`Spec.enc` is built only from the library's encodings in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/`. Each is an injective
`α ↪ List Bool`, so `Spec.enc` is injective by composition.

| Component | Encoding | Library pieces |
|---|---|---|
| natural number `n` (identifiers, labels, keys, denominators) | binary digits, least significant first (`Nat.bits n`, of length `Nat.size n`; `0` is the empty word) | `encNat` |
| integer `num` (numerators) | sign bit (`true` iff negative), then the binary digits of `|num|` | `encIntBin` |
| `Obj` | tag bit (`false` = node, `true` = edge), then the identifier in binary | `encSum encNat encNat` through `objToSum : Obj ↪ ℕ ⊕ ℕ` |
| `ValueCode` | tag bit (`false` = `nat n`, `true` = `rat num den`); then `n` in binary, or the framed `encIntBin num` followed by `den` in binary | `encSum encNat (encPair encIntBin encNat)` through `valueCodeToSum : ValueCode ↪ ℕ ⊕ (ℤ × ℕ)` |
| edge `(e, s, t)` | `encPair encNat (encPair encNat encNat)` | `encEdge` |
| label `(o, ℓ)` | `encPair encObj encNat` | `encLabel` |
| property `(o, k, v)` | `encPair encObj (encPair encNat encValueCode)` | `encProp` |
| list | concatenation of the framed codes of its elements | `encList` |
| property graph | `encPair (encList encNat) (encPair (encList encEdge) (encPair (encList encLabel) (encList encProp)))` applied to `(nodes, edges, labels, props)` | `graphToTuple` |

`frame w` is the library's self-delimiting word: each bit `b` of `w` becomes `true, b`, and
the word ends with `false`, so its length is `2|w| + 1`. `encPair e₁ e₂ (a, b)` is
`frame (e₁ a) ++ e₂ b`. The last component of a pair is not framed, because it extends to the
end of the word.

### Choices

1. **Binary numbers.** All numbers (identifiers, labels, keys, numerators, denominators) are
   written in binary, as in `Problem.size`, which counts `max 1 (Nat.size n)` bits per
   natural number. Unary numbers would change the measured size exponentially.
2. **Lists as given.** The four lists are encoded in their given order, with duplicates
   kept. Different lists that denote the same graph (for example, permuted node lists) get
   different codes. This is permitted, since `Spec.enc` only needs to be injective on
   `Problem.Instance`, which is the type of lists. Invalid graphs (dangling edges, repeated
   edge identifiers, codes of the wrong kind for `M`, a zero denominator, ...) are encoded
   like any other instance. `Problem.IsYes` makes them no-instances.
3. **Rationals unnormalized.** `rat num den` is encoded as the pair `(num, den)` exactly as
   given, without reduction to lowest terms. This follows `Problem.ValueCode`, which is a
   code and not a value.
4. **Tags.** One tag bit distinguishes nodes from edges in `Obj` and `nat` from `rat` in
   `ValueCode` (`encSum`). This matches the tag bits counted by `Obj.size` and
   `ValueCode.size`.
5. **Library encodings only.** No new bit-level format is introduced. The encoding is the
   composition of `encNat`, `encIntBin`, `encSum`, `encPair` and `encList` that the
   library's machine combinators are written for. It is a computable definition, checked by
   compilation in `scripts/CheckSpec.lean`.

## Size bounds

`Problem.size` and the length of `Spec.enc` are linearly related. Both bounds are proved
with exponent `d = 1`:

- `Spec.enc_length_le`: `(enc G).length ≤ 80 * (size G + 1)`;
- `Spec.size_le_enc`: `size G ≤ 3 * ((enc G).length + 1)`.

The proofs compare the elements one at a time (`node_upper`/`node_lower`, `edge_upper`/
`edge_lower`, `label_upper`/`label_lower`, `prop_upper`/`prop_lower`) and then sum over
each list (`sum_map_le_mul`). They use three facts:

- `Nat.size n ≤ natBits n ≤ Nat.size n + 1`;
- `1 ≤ natBits n`, which pays for the frame delimiters;
- `length_frame`: `|frame w| = 2|w| + 1`.

`length_enc` gives the exact length of `Spec.enc G` as a sum over the four lists, and
`size_eq` unfolds `Problem.size` into the per-element costs `nodeSize`, `edgeSize`,
`labelSize` and `propSize`.

## Checking

`scripts/check.sh` prints `CHECK PASSED`. `MainStatement` is neither proved nor assumed.
`Spec.enc_length_le` and `Spec.size_le_enc` depend only on `propext`, `Classical.choice`
and `Quot.sound`.
