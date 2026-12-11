# Notes on `Spec.lean`

`Spec.lean` states Proposition 3.10 of *Minimizing Conjunctive Regular Path
Queries* (Figueira, Morvan, Romero): “Testing whether a (U)CRPQ is strongly
minimal is ExpSpace-hard”, for both values of the fixed part (`Problem.Param.crpq`
and `Problem.Param.ucrpq`).

## The statement

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.PolyTimeHard @Cslib.Complexity.EXPSPACE Spec.enc {i | Problem.IsYes q i}
```

`Cslib.Complexity.PolyTimeHard C encB B` says that every problem in the class `C`,
with any encoding of its instances as bit strings, reduces to `B` by a map
computable in polynomial time (multi-tape Turing machines) with respect to the
source encoding and `encB`. `Cslib.Complexity.EXPSPACE enc` is the union over `k` of
`DSPACE enc (2 ^ n ^ k)`. The statement is neither proved nor assumed.

## The encoding `Spec.enc`

The encoding is built only from the library's standard encodings
(`Turing.MultiTapeTM`):

* `encNat`: a natural number as its binary digits, least significant first
  (`Nat.bits`; length `Nat.size n`, so `0` is the empty word).
* `encPair e₁ e₂`: a pair `(a, b)` as `frame (e₁ a) ++ e₂ b`, where `frame` doubles
  every bit as `true, b` and appends a terminating `false` (length `2|e₁ a| + 1 + |e₂ b|`).
* `encList e`: a list as the concatenation of the framed encodings of its elements
  (length `Σ (2|e a| + 1)`).
* `encOfEquiv e enc`: a structure through an equivalence with the tuple of its fields.

The layers, from the inside out:

| Declaration | Type | Encoding |
|---|---|---|
| `encTrans` | `ℕ × ℕ × ℕ` (a transition `(p, a, q)`) | `encPair encNat (encPair encNat encNat)` |
| `encNFA` | `Problem.NFAData` | via `nfaEquiv` (fields `initial`, `final`, `trans`, in this order): `encPair (encList encNat) (encPair (encList encNat) (encList encTrans))` |
| `encAtom` | `Problem.AtomData` | via `atomEquiv` (fields `src`, `lang`, `tgt`): `encPair encNat (encPair encNFA encNat)` |
| `encCRPQ` | `Problem.CRPQData` | via `crpqEquiv` (fields `out`, `atoms`): `encPair (encList encNat) (encList encAtom)` |
| `enc` | `Problem.Instance = Problem.UCRPQData` | via `ucrpqEquiv` (field `disjuncts`): `encList encCRPQ` |

Injectivity comes from the library's embeddings and the equivalences, so `enc` is a
`Function.Embedding` by construction. All components are computable definitions; the
acceptance check compiles `Spec.enc`.

### Choices

1. **Library encodings only.** No new bit-level representation is introduced; the
   encoding is the canonical “tuple of fields, lists framed, numbers in binary”
   layout recommended by the library's manual, with the field order of the
   structures of `Problem.lean`.
2. **Numbers in binary.** Letters, NFA states and variables are encoded in binary
   (`encNat`), matching `Problem.numSize` (binary length plus one), so the encoding
   length and `Problem.size` are linearly related.
3. **No special treatment of CRPQ inputs.** For `Param.crpq` the instance is still a
   UCRPQ (as in `Problem.lean`); the same encoding is used for both values of the
   fixed part, and one-disjunct inputs are not encoded differently.
4. **No well-formedness filtering.** Every value of `Problem.Instance` is encoded,
   including ill-formed UCRPQs (output arities differing between disjuncts) and the
   empty union, which is encoded as the empty word. Such inputs are no-instances by
   the definition of `Problem.IsYes`.
5. **Multiplicities and order are kept.** Lists (initial/final states, transitions,
   output variables, atoms, disjuncts) are encoded as lists, with their order and
   repetitions, as `Problem.Instance` represents them.

## Size bounds

Both bounds are linear and proved in full:

* `Spec.enc_length_le`: `(enc i).length ≤ 43 * (Problem.size i + 1)`
  (stated as `∃ c d, … ≤ c * (size + 1) ^ d` with `c = 43`, `d = 1`);
* `Spec.size_le_enc`: `Problem.size i ≤ 3 * ((enc i).length + 1)` (`c = 3`, `d = 1`).

They are obtained layer by layer (transitions, NFAs, atoms, CRPQs, UCRPQs) from the
exact length formulas of `encPair` and `encList` (`length_encPair`, `length_encList`)
and `Nat.size_eq_bits_len`. The constants account for the doubling of a framed
component at each of the nesting levels.

## Axioms

`Spec.enc_length_le` and `Spec.size_le_enc` use only `propext` and `Quot.sound`;
`MainStatement` (a definition) uses only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`.
