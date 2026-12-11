# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15, item 1, first sentence, of "Query Repairs" (ten Cate, Kolaitis,
Lutz, ICDT 2025; Theorem 5.16 in the full version):

> edit-dist-bounded-fitting-existence is Σᵖ₂-complete (provided the distance bound is given in
> unary).

The statement is

```lean
def MainStatement : Prop := Cslib.Complexity.SigmaPComplete 2 Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.SigmaPComplete k encB B` (in
`CslibFrontier/Computability/Complexity/Classes/PH/Reduction.lean`) means `PolyTimeComplete` for
the class `SigmaP k`. So `B` is in `Σᵖ_k` under the encoding `encB`, and every problem in `Σᵖ_k`,
under any encoding of its instances as bit strings, many-one reduces to `B` in polynomial time.
The machine model is the library's multi-tape Turing machines. This is the standard notion of
Σᵖ₂-completeness under polynomial-time many-one reductions, which is the one the paper uses.

## The encoding `Spec.enc`

`Spec.enc` is built only from the library's standard encodings in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/`, as the library's manual
recommends ("Reuse `encBits`, `encBool`, binary `encNat`, unary `encUnary`, `encPair` and
`encList` before defining another representation"). The building blocks are:

* `frame w`: each bit `b` of `w` becomes `true, b`, followed by a terminating `false`. Its length is
  `2|w| + 1`. This makes a word self-delimiting.
* `encNat n`: the binary digits of `n`, least significant first (`Nat.bits n`; `0` is the empty
  word). Its length is `Nat.size n`.
* `encUnary n`: `n` copies of `true`.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* `encList e [a₁, …, aₙ] = frame (e a₁) ++ … ++ frame (e aₙ)`.
* `enc_structure eS : S where f₁ : e₁, …, fₙ : eₙ` encodes a structure as the right-nested tuple
  `encPair e₁ (encPair e₂ (… eₙ))` of its fields, in declaration order. Every field except the
  last is framed.

The layout of an instance is:

| Lean | Encoding |
|---|---|
| number (arity, relation symbol, variable, value) | `encNat` (binary) |
| `Problem.Atom = ℕ × List ℕ`, i.e. `R(a₁,…,aₙ)` | `Spec.encAtom = encPair encNat (encList encNat)`: framed binary `R`, then the framed binary arguments |
| `Problem.CQ` | `Spec.encCQ`: tuple (`answer : encList encNat`, `body : encList encAtom`) |
| `Problem.DataExample` | `Spec.encDataExample`: tuple (`facts : encList encAtom`, `tuple : encList encNat`) |
| `Problem.Instance` | `Spec.encInstance`: tuple (`schema : encList encNat`, `query : encCQ`, `pos : encList encDataExample`, `neg : encList encDataExample`, `bound : encUnary`) |

`Spec.enc` is `Spec.encInstance`. It is a computable definition, and injectivity is part of the
`↪` structure, which the library's combinators supply.

## Choices

* **Numbers in binary, bound in unary.** Every number in the input (arities, relation symbols,
  variables, values) is written in binary. The distance bound `d` is written in unary, as
  Theorem 5.15(1) specifies and `Problem.size` counts it (`d + 1` symbols). With a binary bound
  the problem would be a different one, so this choice is part of the statement.
* **The bound is the last field.** `enc_structure` fixes the field order to the declaration order of
  `Problem.Instance`, so the unary bound is the last, unframed component. It is delimited by the end
  of the word, and its `d` ones occupy exactly `d` bits.
* **Encoding the Lean value as is.** Lists are encoded with their order and duplicates. The schema is
  encoded even though only its use by atoms matters. Ill-formed instances (wrong arities, unsafe
  queries, repeated answer variables, examples of the wrong arity) are encoded like any other
  value. `Problem.IsYes` declares them no-instances. Different Lean values that denote the same
  mathematical input (for example, with the facts listed in a different order) get different
  words. They have the same membership in `Problem.IsYes`, so this does not change the problem.
* **Reuse of the library encodings** rather than a custom bit layout. As a result,
  `enc_structure` also generates the library's projection and constructor rules
  (`encInstance_query_polyTime` and the like) for these encodings.

## Size bounds

`Problem.size` and `(Spec.enc i).length` are linearly related, and both bounds are proved in full:

* `Spec.enc_upper : (enc x).length ≤ 56 * size x`, giving `Spec.enc_length_le` with `c = 56`,
  `d = 1`;
* `Spec.enc_lower : size x ≤ (enc x).length`, giving `Spec.size_le_enc` with `c = 1`, `d = 1`.

The proof goes level by level: numbers, lists of numbers, atoms, CQs, data examples, instances.
At each level the framing overhead (a factor `2` and one extra bit per component) is compared
with the `bits n = max (Nat.size n) 1` digits and the separators that `Problem.size` counts.
The generic lemmas `Spec.length_encList_le` and `Spec.sum_le_length_encList` carry a
per-element bound over to a list. The axioms used are `propext` and `Quot.sound` only.
`scripts/check.sh` prints `CHECK PASSED`.
