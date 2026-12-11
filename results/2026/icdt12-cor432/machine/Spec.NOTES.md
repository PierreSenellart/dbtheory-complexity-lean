# Notes on Spec.lean

`Spec.lean` states Corollary 4.3, item 2 of Comer and Tannen ("`MA^Datalog_dec` and
`MA^sp-Datalog_dec` are EXP-complete") as

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXP Spec.enc {i | Problem.IsYes q i}
```

Here `q : Problem.Param` ranges over all fixed parts: the query class (`datalog` or `spDatalog`)
and the fixed EDB schema `Σ`. `PolyTimeComplete` is membership in `EXP` (time `O(2 ^ n ^ k)`
for some `k`, where `n` is the length of the encoded input) together with hardness under
polynomial-time many-one reductions. `MainStatement` is stated only. It is neither proved nor
assumed.

## The encoding `Spec.enc`

The encoding uses only the library's primitive codecs from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

| Codec | Word |
|---|---|
| `encNat n` | binary digits of `n`, least significant first (`Nat.bits`; `0` is the empty word) |
| `encPair e₁ e₂ (a, b)` | `frame (e₁ a) ++ e₂ b`, where `frame w` writes each bit `b` as `true b` and ends with `false` |
| `encSum e₁ e₂` | `false :: e₁ a` for `inl a`, `true :: e₂ b` for `inr b` |
| `encList e [a₁, …, aₖ]` | `frame (e a₁) ++ … ++ frame (e aₖ)` |

Each type of `Problem` is first sent to a nesting of products, sums and lists by a
structural map that is injective by construction (the `…To…` functions, each with an
injectivity lemma). That nesting is then encoded with the codecs above, and the two are
composed with `Function.Embedding.trans`. Injectivity of `enc` therefore follows from the
library's codecs and is part of the `↪` type. Everything is computable.

| Type | Intermediate form | Encoding |
|---|---|---|
| `Term` | `var x ↦ inl x`, `const c ↦ inr c` | `encSum encNat encNat` (`encTerm`) |
| `IdbSym` | `(name, arity)` | `encPair encNat encNat` (`encIdb`) |
| `Literal` | one summand per constructor, in declaration order, right-nested: `edb R ts ↦ inl (R, ts)`, `idb S ts ↦ inr (inl (S, ts))`, `eq s t ↦ inr (inr (inl (s, t)))`, `negEdb R ts ↦ inr (inr (inr (inl (R, ts))))`, `neq s t ↦ inr (inr (inr (inr (s, t))))` | nested `encSum` of `encPair encNat (encList encTerm)`, `encPair encIdb (encList encTerm)`, `encPair encTerm encTerm`, `encPair encNat (encList encTerm)`, `encPair encTerm encTerm` (`encLiteral`). The tags are `0`, `10`, `110`, `1110`, `1111`. |
| `Rule` | `(headSym, headVars, body)` | `encPair encIdb (encPair (encList encNat) (encList encLiteral))` (`encRule`) |
| `Program` | `(rules, ans)` | `encPair (encList encRule) encIdb` (`encProgram`) |
| `Fact = ℕ × List ℕ` | itself | `encPair encNat (encList encNat)` (`encFact`) |
| `Instance` | `(query, inst, tuple)` | `encPair encProgram (encPair (encList encFact) (encList encNat))` (`Spec.enc`) |

### Choices

1. **Library codecs only.** No new bit-level representation is introduced. The encoding is
   built from `encNat`, `encPair`, `encSum` and `encList`, so its words are those that the
   library's machine certificates read.
2. **Numbers in binary.** All natural numbers (variables, constants, EDB indices, IDB names
   and arities) are written in binary, as in `Problem.size` (`numSize n = max 1 (Nat.size n)`).
   A unary encoding would be exponentially longer than `Problem.size` and would change the
   problem.
3. **Constructors as sums.** `Term` and `Literal` are encoded through right-nested binary sums,
   one summand per constructor, in declaration order. A literal therefore starts with a tag of
   1 to 4 bits.
4. **Structures as right-nested tuples.** `IdbSym`, `Rule`, `Program` and `Instance` are
   encoded as right-nested pairs of their fields, in declaration order. This is the layout that
   the library's `enc_structure` command produces.
5. **Lists kept as given.** The instance `I` is encoded as the list `x.inst`, in its order and
   with any duplicates, and so are rule bodies, rule lists and tuples. The encoding is of the raw
   `Instance` value, so it is injective on `Instance`, not on the set `x.inst.toFinset`.
   `Problem.size` also counts duplicates (Problem.NOTES.md, item 9).
6. **Fixed part not encoded.** The query class and the schema `Σ` are in `Problem.Param` and do
   not appear in the word. The well-formedness conditions of `Problem.IsYes` are not enforced by
   the encoding. Every `Instance`, including ill-formed ones, has a word, and the ill-formed ones
   are no-instances.
7. **Words outside the image.** Bit strings that do not encode an `Instance` are not inputs of
   the problem. `PolyTimeComplete` and `EXP` in the library are defined relative to an embedding
   `α ↪ List Bool` and speak only about encoded values.

## Size bounds

Both bounds are linear (exponent `d = 1`) and are proved by structural lemmas, one per type:
`(e x).length + 1 ≤ A * size x` (upper) and `size x ≤ B * ((e x).length + 1)` (lower).

- For numbers, `(encNat n).length = Nat.size n` (Mathlib's `Nat.size_eq_bits_len`) and
  `numSize n = max 1 (Nat.size n)`.
- For a list (`encList_upper`, `encList_lower`), an element bound with constant `A` gives a
  list bound with constant `2A + 1` (upper) or `A + 1` (lower). Each element costs
  `2 * |e a| + 1` bits, and `listSize` adds one unit.
- Pairs and sums add a factor of at most 2 per nesting level and a constant number of tag bits.
  The constant `1 + …` terms in `Problem.size` absorb the tag bits.

The resulting constants are `(enc i).length + 1 ≤ 140 * Problem.size i` (`Spec.enc_upper`) and
`Problem.size i ≤ 4 * ((enc i).length + 1)` (`Spec.enc_lower`). From these:

- `Spec.enc_length_le` holds with `c = 140`, `d = 1`;
- `Spec.size_le_enc` holds with `c = 4`, `d = 1`.

The encoded length and `Problem.size` are therefore within constant factors of each other.
Membership in `EXP` and polynomial-time reductions are thus insensitive to the choice between
them.
