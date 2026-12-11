# Notes on `Spec.lean`

`Spec.lean` states Lemma 17 of the paper ("Deciding boundedness of connected linear monadic
queries in plain datalog is PSpace-hard") as

```lean
def MainStatement : Prop := Cslib.Complexity.PSPACEHard Spec.enc {i | Problem.IsYes i}
```

`Cslib.Complexity.PSPACEHard encB B` (cslib-frontier,
`CslibFrontier/Computability/Complexity/Classes/Space.lean`) is `PolyTimeHard @PSPACE encB B`.
It says that every problem in `PSPACE`, under any encoding of its instances, reduces to `B` by a
polynomial-time many-one reduction computed by a multitape Turing machine on the encoded words.
`MainStatement` is stated only. It is neither proved nor assumed.

## The encoding `Spec.enc`

The encoding uses only the library's standard combinators from
`Turing.MultiTapeTM`, as the library's manual recommends ("Reuse `encBits`, `encBool`,
binary `encNat`, unary `encUnary`, `encPair` and `encList` before defining another
representation"):

| Object | Encoded as | Combinator |
|---|---|---|
| natural number `n` (relation symbol, variable, goal) | little-endian binary digits `n.bits` | `encNat` |
| atom `R(Z₁,…,Zₘ)` | pair `(R, [Z₁,…,Zₘ])` | `encAtom = atomTuple.trans (encPair encNat (encList encNat))` |
| rule `C(X) ← R₁(U₁) ∧ ⋯ ∧ Rₛ(Uₛ)` | pair `(head, [R₁(U₁),…,Rₛ(Uₛ)])` | `encRule = ruleTuple.trans (encPair encAtom (encList encAtom))` |
| instance `(π, G)` | pair `(rules of π, G)` | `enc = instanceTuple.trans (encPair (encList encRule) encNat)` |

`atomTuple`, `ruleTuple` and `instanceTuple` are the injections of the structures
`Problem.Atom`, `Problem.Rule` and `Problem.Instance` into the tuples of their fields, in
declaration order.

The library's word format is as follows. `frame w` writes each bit `b` of `w` as `true b` and
ends with `false`. `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`, and `encList e` concatenates
the framed encodings of the elements. So every component except the last of a pair is
self-delimiting, and so is every element of a list. Injectivity of each level follows from the
library's injectivity of `encPair`, `encList` and `encNat`. Composing embeddings with
`Function.Embedding.trans` keeps them injective.

### Choices

1. **Binary numbers.** Relation symbols, variables and the goal are natural numbers in
   `Problem.lean`, and they are written in binary (`encNat`), not in unary. This matches
   `Problem.size`, which counts every symbol occurrence by the length of its binary
   representation (`Problem.bits n = max 1 (Nat.size n)`). Note that `encNat 0 = []`, so the
   number `0` occupies only its frame bit.
2. **The rules as a list, in order.** The program is encoded as the list `I.rules` as given,
   duplicates and order included, because `Problem.Instance` stores a list. Two instances that
   differ only in the order of their rules are different instances and get different words.
   This is required for injectivity on `Problem.Instance`.
3. **No well-formedness filtering.** Every value of `Problem.Instance` is encoded, including
   ill-formed programs (unsafe, non-monadic, inconsistent arities, and so on). The conditions of
   `Problem.WellFormed` belong to `Problem.IsYes`, as `Problem.NOTES.md` describes, so ill-formed
   instances are no-instances. The encoding does not treat them specially.
4. **Field order.** In each structure the fields are encoded in declaration order. The goal
   comes after the rule list, so it is the unframed last component.
5. **Words outside the image.** Not every bit string encodes an instance. `PSPACEHard` only
   constrains reductions *into* the image of `enc`, so no convention for other words is needed.
6. **Computability.** `enc` is a plain computable definition built from computable library
   combinators. The check compiles a definition that uses it.

## Size bounds

Both bounds are proved in `Spec.lean` and are linear:

* `enc_length_le`: `(enc i).length ≤ 30 * (Problem.size i + 1)`.
  The chain of bounds is
  `|encNat n| = Nat.size n ≤ bits n`, then `|encAtom a| ≤ 3 · atomSize a`, then
  `|encRule r| ≤ 7 · ruleSize r`, then `|encList encRule π| ≤ 15 · Σ ruleSize`, and finally
  `|enc i| ≤ 30 · size i + 1`. The proof uses `1 ≤ bits n` to absorb the frame bits.
* `size_le_enc`: `Problem.size i ≤ (enc i).length + 1`.
  Each number satisfies `bits n ≤ |encNat n| + 1`, and the frame bit of a framed number pays for
  the `+1`. Only the final, unframed goal needs the global `+1`.

So the input size the library measures (`(enc i).length`) and the paper's size measure
(`Problem.size`, see `Problem.NOTES.md`, item 7) are polynomially (in fact linearly) related.
Hardness under `enc` therefore matches hardness with respect to `Problem.size`.

## Auxiliary declarations

Besides `enc`, `enc_length_le` and `size_le_enc`, the namespace `Spec` contains:

* the tuple injections `atomTuple`, `ruleTuple` and `instanceTuple`;
* the component encodings `encAtom` and `encRule`;
* the helper length lemmas `length_encNat`, `one_le_bits`, `length_encNat_le_bits`,
  `bits_le_length_encNat`, `length_encList_le`, `le_length_encList`, `one_le_atomSize`,
  `one_le_ruleSize`, `length_encAtom`, `length_encRule`, `length_enc`, `length_encAtom_le`,
  `atomSize_le_length_encAtom`, `length_encRule_le` and `ruleSize_le_length_encRule`.

All of them are fully proved, with no `sorry` and only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).
