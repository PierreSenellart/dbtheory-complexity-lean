# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15, item 3, of ten Cate, Kolaitis, Lutz, *Query Repairs*
(ICDT 2025), which is Theorem 5.17(4) in the full version:
"⪯^edit-dist-repair-verification is Π^p_2-hard and in Σ^p_3". Both bounds are stated:

```lean
open Cslib.Complexity in
def MainStatement : Prop :=
  ({i | Problem.IsYes i} ∈ SigmaP 3 Spec.enc) ∧ PiPHard 2 Spec.enc {i | Problem.IsYes i}
```

* `SigmaP 3 enc` (`CslibFrontier/Computability/Complexity/Classes/PH.lean`) is the class Σ^p_3.
  A problem belongs to it if some polynomial-time verifier, given the encoded instance followed
  by the certificates, decides it under three alternating blocks of polynomially long
  certificates, the first block existential.
* `PiPHard 2 enc B` (`.../Classes/PH/Reduction.lean`) says that every problem in Π^p_2 reduces
  to `B` by a polynomial-time many-one reduction. The Π^p_2 problem may be over any type and use
  any encoding.

`MainStatement` is neither proved nor assumed.

## The encoding `Spec.enc`

The encoding uses only three encodings from the library
(`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/`):

* `encNat`: a natural number as its binary digits, least significant first (`Nat.bits`).
  `0` is encoded as the empty string.
* `frame w`: each bit `b` of `w` becomes `[true, b]`, followed by a final `[false]`. The
  framed string is self-delimiting.
* `encList e`: a list as the concatenation of the framed encodings of its elements.
* `encPair e₁ e₂`: a pair as the framed encoding of its first component, followed by the
  encoding of its second component.

The structures of `Problem.lean` are first mapped injectively to nested pairs:

| Lean type | intermediate value | encoder |
|---|---|---|
| `Atom` `R(t₁,…,tₙ)` | `(rel, args) : ℕ × List ℕ` | `encAtom = encPair encNat (encList encNat)` |
| `CQ` | `(head, body) : List ℕ × List Atom` | `encCQ = encPair (encList encNat) (encList encAtom)` |
| `DataExample` | `(facts, tuple) : List Atom × List ℕ` | `encEx = encPair (encList encAtom) (encList encNat)` |
| `Instance` | `(query, pos, neg, candidate)` | `enc = encPair encCQ (encPair (encList encEx) (encPair (encList encEx) encCQ))` |

Each encoder is an embedding: the map to nested pairs is injective (`atomToPair`, `cqToPair`,
`exToPair`, `instToTuple`), and it is composed with library embeddings by
`Function.Embedding.trans`. All of these are computable definitions, and so is `enc`.

### Choices

1. **Library encodings, not a custom format.** The encoding is the standard one built into the
   library's polynomial-time calculus (`encPair`, `encList`, `encNat`). `encPair` is also how
   `SigmaP` attaches certificates to the encoded instance (`encPair enc encBits`).
2. **Binary numbers.** Relation names, variables and values are written in binary, as
   `Problem.size` counts them (`bitLen n = Nat.log 2 n + 1`). Unary numbers would make the
   encoding exponentially longer than `Problem.size`, so the size bounds would fail.
3. **Arity of a relation symbol.** It is not encoded separately. It is the length of the argument
   list, which the encoding records, as in `Problem.Atom.symbol`.
4. **Order of the components.** The fields are encoded in the order they are declared in
   `Problem.Instance`: `q`, `E⁺`, `E⁻`, `q'`. The examples and facts are encoded as the given
   lists, keeping their order and any duplicates. `Problem.IsYes` ignores both, through
   `toFinset`. The encoding encodes the input representation, not a canonical form.
5. **Ill-formed inputs.** All values of `Problem.Instance` are encoded, including those that are
   not well-formed (for example, examples of the wrong arity). They are no-instances of
   `Problem.IsYes`. Strings that are not in the image of `enc` are not instances at all.
   `SigmaP` and the reductions in `PiPHard` only concern strings in the image of `enc`.

## Size bounds

Both bounds are linear (`d = 1`) and are proved in full:

* `enc_length_le`: `(enc i).length ≤ 64 * (Problem.size i + 1)`.
* `size_le_enc`: `Problem.size i ≤ 1 * ((enc i).length + 1)`.

The proof proceeds level by level. For a natural number, `(encNat n).length = Nat.size n`, and
`Nat.size n ≤ bitLen n ≤ Nat.size n + 1`. Framing doubles a length and adds one. The lemmas
`encList_length_le` and `sum_le_encList_length` carry the bounds of the elements over to lists.
Each `+ 1` that `Problem.size` adds for a delimiter makes up for the frame delimiters. The
constants are `4` for atoms, `16` for CQs and data examples, and `64` for instances. `omega`
checks the arithmetic at each level.

## Axioms

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for
`MainStatement`, `Spec.enc_length_le` and `Spec.size_le_enc`. `scripts/check.sh` prints
`CHECK PASSED`.
