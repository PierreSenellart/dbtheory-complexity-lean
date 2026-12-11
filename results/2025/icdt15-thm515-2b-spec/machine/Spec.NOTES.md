# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15, item 2, second sentence, of ten Cate, Kolaitis and Lutz, *Query
Repairs* (ICDT 2025). It applies to ⪯^edit-dist-specialization-existence through the theorem's
closing sentence. The claim is coNP-completeness when the number of examples is bounded. The
problem family is `Problem.IsYes q`, with `q : Problem.Param = (arity, maxExamples)`; see
`Problem.NOTES.md`.

## The statement

```lean
open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ coNP Spec.enc) ∧
  (∃ q, coNPHard Spec.enc {i | Problem.IsYes q i})
```

* `coNP enc` is the library's class `{A | Aᶜ ∈ NP enc}`
  (`CslibFrontier/Computability/Complexity/Classes/NP.lean`). Here `NP enc` uses
  polynomial-time verifiers. The verifier runs on `encPair enc encBits (instance, certificate)`,
  and the certificate length is a polynomial in `(enc i).length`.
* `coNPHard enc B` is `PolyTimeHard @coNP enc B`
  (`CslibFrontier/Computability/Complexity/Reduction.lean`). It says that every problem in coNP
  has a polynomial-time many-one reduction to `B`, whatever its instance type and encoding.
* Membership is required for every value of the fixed part, meaning every arity `k` and every
  bound `N` on the number of examples. Hardness is required for some value. The task fixes this
  form.
* The fixed part `q` is not part of the encoded input. Each `q` gives a separate problem over
  the same instance type `Problem.Instance`, and all of them use the same encoding `Spec.enc`.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

The encoding is built only from the library's standard combinators
(`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings`):

| Combinator | Meaning |
|---|---|
| `encNat n` | `Nat.bits n`, the binary digits of `n`, least significant first (`0` ↦ `[]`) |
| `frame w` | each bit `b` of `w` becomes `[true, b]`, followed by the terminator `[false]` |
| `encList e l` | the concatenation of `frame (e a)` over the elements `a` of `l`, in list order |
| `encPair e₁ e₂ (a, b)` | `frame (e₁ a) ++ e₂ b` |

Each structure of `Problem` is encoded as the tuple of its fields, in declaration order:

| Type | Encoding |
|---|---|
| `Fact` (`rel`, `args`) | `encPair encNat (encList encNat) (rel, args)` (`Spec.encFact`) |
| `DataExample` (`facts`, `tuple`) | `encPair (encList encFact) (encList encNat)` (`Spec.encDataExample`) |
| `CQ` (`head`, `body`) | `encPair (encList encNat) (encList encFact)` (`Spec.encCQ`) |
| `Examples` (`pos`, `neg`) | `encPair (encList encDataExample) (encList encDataExample)` (`Spec.encExamples`) |
| `Instance` (`query`, `examples`) | `encPair encCQ encExamples` (`Spec.enc`) |

Choices:

1. **Binary numbers.** Relation symbols, values and variables are encoded in binary, matching
   `Problem.natSize`, which counts the binary length of each number. Nothing is encoded in
   unary.
2. **Lists are kept as given.** The encoding keeps the order and any repeated entries of every
   list: fact lists, argument lists, tuples, answer variables, and the lists `E⁺` and `E⁻`.
   It does not normalize a set to a canonical list. So two inputs that differ only in order or
   repetition get different encodings. This matches `Problem.Instance`, which also tells them
   apart, and `Problem.size`, which counts every entry.
3. **Every instance is encoded, well formed or not.** The encoding has no side conditions.
   Inputs that fail `Problem.WellFormed` still have encodings, and they are no-instances by the
   definition of `Problem.IsYes`. The relation-symbol arities are not encoded separately: each
   atom's arity is the length of its argument list.
4. **Injectivity.** Each structure-to-tuple map is injective, since structures are determined
   by their fields. `encPair` and `encList` are embeddings in the library. So `Spec.enc` is an
   embedding, and it is a computable definition.
5. **Polynomial equivalence with `Problem.size`.** Both bounds are linear (`d = 1`):
   * `Spec.enc_length_le`: `(enc i).length ≤ 60 * (size i + 1)`.
   * `Spec.size_le_enc`: `size i ≤ 4 * ((enc i).length + 1)`.

   The proofs go level by level through facts, data examples, CQs and instances. They use the
   exact length formulas `|frame w| = 2|w| + 1` and `|encNat n| = Nat.size n`. Each framed
   element of an encoded list contributes at least one bit. That bit pays for the one unit per
   list entry in `Problem.listSize`, and for the minimum of one bit that `Problem.natSize`
   gives to the number `0`.
