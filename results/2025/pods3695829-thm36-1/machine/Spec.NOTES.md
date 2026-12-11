# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.6 (1) of Calautti, Livshits, Pieris, Schneider, *Below and Above
Why-Provenance for Datalog Queries* (PODS 2024): for each C ∈ {Dat, LDat},
WhyMultiplicity_ALL[C] is NP-complete in data complexity. The problems are those of
`Problem.lean`, one for each fixed part `q : Problem.Param` (a class C and a well-formed query Q
from C).

## The statement

`MainStatement` is the required definition, verbatim:

- **membership**: for every `q`, `{i | Problem.IsYes q i} ∈ NP Spec.enc`.
  `Cslib.Complexity.NP` is the verifier definition: a polynomial certificate length and a
  verifier computable in polynomial time on a multitape Turing machine.
- **hardness**: for each case `c` (`Dat`, `LDat`), there is a `q` with `Problem.caseOf q = c`
  such that `NPHard Spec.enc {i | Problem.IsYes q i}`. This is `Cslib.Complexity.NPHard` from
  `CslibFrontier.Computability.Complexity.Reduction`, for sets: every NP problem, with any
  encoding, reduces to it by polynomial-time many-one reductions. It is not the promise-problem
  version of the same name.

The query is part of the fixed part, so this is data complexity: the query does not appear in
the encoded input, and the polynomials may depend on it.

## The encoding `Spec.enc`

The encoding uses only the library's standard bit-string encodings
(`Turing.MultiTapeTM`). It is injective by construction and computable.

| Object | Encoding |
|---|---|
| natural number (constant, predicate name, arity, multiplicity `k`) | `encNat`: little-endian binary digits `n.bits` (`0` is the empty word) |
| `Problem.Pred` | `encPred`: framed `name`, then `arity` |
| `Problem.Fact` | `encFact`: framed `encPred pred`, then `encList encNat args` |
| bag entry `(α, k) : Fact × ℕ` | `encBagEntry = encPair encFact encNat`: framed fact, then `k` in binary |
| `Problem.Instance` | `encInstance`: framed `encList encFact db`, framed `encList encNat tuple`, then `encList encBagEntry bag` |
| `Spec.enc` | `encInstance` |

Library combinators used:

- `frame w` doubles each bit, writing `b` as `true b`, and ends with `false`. Its length is
  `2|w| + 1`, and a framed word can be split off any word that follows it.
- `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
- `encList e [a₁, …, aₙ] = frame (e a₁) ++ … ++ frame (e aₙ)`.
- `enc_structure` turns each record into the right-nested `encPair` tuple of its fields, in
  declaration order: every field except the last is framed. It also generates
  `encX_apply`, injectivity, and projection/constructor rules for `fun_prop`/`polytime`, in the
  namespace `Spec`.

### Choices

- **Binary numbers.** Every number, including the multiplicities `k` of the bag, is in binary,
  as the paper says and as `Problem.size` counts them. Unary would make the encoding
  exponentially longer than `Problem.size`.
- **Lists as given.** The database, the tuple and the bag are encoded as the lists of the
  `Problem.Instance` value, in order and with any repetitions. `Problem.lean` reads `db` and
  `bag` as sets (only membership matters), but the encoding must be injective on
  `Problem.Instance`, so distinct lists that denote the same set get distinct codes. All of them
  have the same yes/no answer, because `IsYes` only uses membership.
- **Predicates carry their arity.** As in `Problem.lean`, a fact's predicate is the pair
  (name, arity), and both are encoded. The arity of a fact is not checked against the length of
  its argument list by the encoding. Ill-formed instances get codes too, and `IsYes` rejects
  them.
- **No well-formedness restriction on codes.** `enc` covers every `Problem.Instance`. Bit
  strings that are not codes do not matter, because `NP` and `NPHard` refer to instances through
  `enc`.
- **Field order.** Database, tuple, bag, as the fields of `Problem.Instance` and the input
  `(D, t̄, (D′, µ))` of the paper.

## Size bounds

`Problem.size` counts each number as `numSize n = max 1 (Nat.size n)` bits.
`(encNat n).length = Nat.size n` (`Nat.size_eq_bits_len`), so
`numSize n - 1 ≤ |encNat n| ≤ numSize n`. Both directions are linear:

- `enc_length_le`: `(enc i).length ≤ 22 * (size i + 1)` (constants `c = 22`, `d = 1`). Each
  fact costs at most `5 · factSize` bits, and each framing at most triples a cost of at least 1.
- `size_le_enc`: `size i ≤ (enc i).length + 1` (constants `c = 1`, `d = 1`). Each counted
  number of `numSize n` bits is matched by at least the `2|encNat n| + 1 ≥ numSize n` bits of its
  framed code, or by `|encNat n| + 1` bits when it is the last field.

Both are proved in Lean without `sorry`. `MainStatement` is only defined. It is not proved and
not assumed.

## Files

- `Spec.lean`: encodings, the two size bounds, and `MainStatement`.
- Imports: `Problem`,
  `CslibFrontier.Computability.Complexity.Reduction` (`NP`, `NPHard`),
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure` (`enc_structure`),
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length` (`length_encList`).
