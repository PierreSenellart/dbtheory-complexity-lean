# Notes on `Spec.lean`

## The statement

```lean
def MainStatement : Prop :=
  ∃ q, Cslib.Complexity.DPHard Spec.enc {i | Problem.IsYes q i}
```

Here `q : Problem.Param` is the bound `N` on the number of input examples, which is the fixed part.
The statement says that for some bound `N`, the language of yes-instances of
⪯^cod-specialization-verification with at most `N` examples is DP-hard. The language is taken over
the instances encoded by `Spec.enc`. `Cslib.Complexity.DPHard` is the library's hardness for `DP`
(intersections of an NP and a coNP language) under polynomial-time many-one reductions computed by
multi-tape Turing machines. This matches "DP-hard already for a bounded number of input examples"
in Corollary 4.15, item 2, of the published paper.

## The encoding `Spec.enc`

The encoding is built only from the library's standard encodings in `Turing.MultiTapeTM`:

- `frame w` writes each bit `b` of `w` as `true, b` and ends with `false`. It has length `2|w| + 1`.
- `encNat` writes a natural number in binary, least significant bit first (`Nat.bits`). It writes
  `0` as the empty word.
- `encList e` writes a list as the concatenation of `frame (e x)` over its elements `x`.
- `encPair e₁ e₂` writes `frame (e₁ a) ++ e₂ b`.
- `enc_structure` writes a structure as the right-nested `encPair` tuple of its fields, in
  declaration order. It also generates the field and constructor rules (`fun_prop`/`polytime`)
  that reductions into or out of the type can use.

Layer by layer:

| Lean declaration | Type | Fields, in order |
|---|---|---|
| `Spec.encAtom` | `Problem.Atom` | `rel : encNat`, `args : encList encNat` |
| `Spec.encCQ` | `Problem.CQ` | `answer : encList encNat`, `body : encList encAtom` |
| `Spec.encExample` | `Problem.DataExample` | `facts : encList encAtom`, `tuple : encList encNat` |
| `Spec.encInstance` | `Problem.Instance` | `query : encCQ`, `pos : encList encExample`, `neg : encList encExample`, `candidate : encCQ` |

`Spec.enc` is defined as `Spec.encInstance`. The library's combinators make it injective by
construction, and it is a computable definition.

### Choices

1. **Binary numbers.** Relation names, variables and values are written in binary with `encNat`.
   This matches `Problem.numSize`, which counts a number by its binary length. A unary encoding
   would make the encoding exponentially longer than `Problem.size`.
2. **Lists, not sets.** `E⁺`, `E⁻`, the body atoms and the facts are lists in `Problem`, so they
   are encoded as lists with `encList`. The encoding keeps their order and repetitions. No
   canonical form is imposed, because `Problem.Instance` already distinguishes lists that differ
   in order.
3. **Arity is implicit.** An atom's arity is the length of its argument list, and a query's arity
   is the length of its answer tuple, as in `Problem`. Arities are therefore not encoded
   separately.
4. **Every instance is encoded.** Ill-formed instances are encoded too. Examples are ill-formed
   when a relation name has two arities, a CQ is unsafe, arities disagree, or there are more than
   `N` examples. `Problem.IsYes` makes all of these no-instances. Bit strings that are not
   encodings of any instance are outside the image of `enc`. The library's `DPHard` only concerns
   encoded instances, so their status does not matter.
5. **Library combinators rather than a hand-written serializer.** This keeps the encoding in the
   form that the library's polynomial-time machinery (`polytime`, `fun_prop`) is designed for.
   The field order is the order of the structure declarations in `Problem.lean`.

### Length bounds

Both bounds are linear and are proved in full in `Spec.lean`:

- `enc_length_le`: `(enc i).length ≤ 64 * (size i + 1)`. Each level of framing at most doubles
  the length plus one, and every `numSize`/`atomSize`/`exampleSize` is at least 1. The proof
  shows `|encNat n| ≤ numSize n`, `|encAtom a| ≤ 3·atomSize a`, `|encCQ q| ≤ 7·cqSize q` and
  `|encExample e| ≤ 15·exampleSize e`, then sums them up.
- `size_le_enc`: `size i ≤ (enc i).length + 1`. At each level the size is at most the encoded
  length plus 1. This holds because `numSize n ≤ |encNat n| + 1`, which allows for `0`, encoded
  as the empty word but of size 1. Each framed list element of length `ℓ` takes `2ℓ + 1 ≥ ℓ + 1`
  bits, and that `+1` covers it.

The proofs rely only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
`MainStatement` is stated, and is neither proved nor assumed.
