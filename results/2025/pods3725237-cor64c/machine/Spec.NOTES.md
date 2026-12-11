# Notes on `Spec.lean`

`Spec.lean` states Corollary 6.4, item 3, of Figueira, Morvan, Romero, *Minimizing
Conjunctive Regular Path Queries*, restricted to input queries over simple regular
expressions: for both values of the fixed part (`Problem.Param.crpq`,
`Problem.Param.ucrpq`), the yes-instances form a `Π^p_2`-hard set under polynomial-time
many-one reductions (`Cslib.Complexity.PiPHard 2`), for the bit-string encoding
`Spec.enc` of the instances. `MainStatement` is stated, not proved.

## The encoding `Spec.enc`

The encoding uses only the library's encoding combinators in `Turing.MultiTapeTM`
(all computable, all injective by construction):

| Component | Encoding |
|---|---|
| natural numbers written in binary in `Problem.size` (letters, variables, `k`) | `encNat` — little-endian binary digits `Nat.bits` (`0` is the empty word) |
| `alphabetSize` | `encUnary` — `n` ones |
| lists | `encList e` — concatenation of the framed encodings `frame (e x)` of the elements |
| tuples | `encPair e₁ e₂` — framed first component followed by the second component |
| SRE factors | `encSum encNat (encList encNat)` — one tag bit (`false` for `a⁺`, `true` for `a₁ + ⋯ + aₘ`) followed by the letter, or the list of letters |

(`frame w` doubles every bit of `w`, prefixing it with `true`, and appends `false`; its
length is `2|w| + 1`.)

Structured types are first sent to tuples/sums by explicit equivalences, then encoded:

* `SREFactor ≃ ℕ ⊕ List ℕ` (`factorEquiv`): `plus a ↦ inl a`, `alt as ↦ inr as`;
  encoded by `encFactor`.
* `SRE = List SREFactor`: `encSRE = encList encFactor`.
* `SREAtom ≃ ℕ × SRE × ℕ` (`atomEquiv`, source, label, target):
  `encAtom = encPair encNat (encPair encSRE encNat)`.
* `SRECRPQ ≃ List ℕ × List SREAtom` (`crpqEquiv`, outputs, atoms):
  `encCRPQ = encPair (encList encNat) (encList encAtom)`.
* `Instance ≃ ℕ × List SRECRPQ × ℕ` (`instEquiv`, alphabet size, disjuncts, bound `k`):
  `enc = encPair encUnary (encPair (encList encCRPQ) encNat)`.

Injectivity of `enc` follows from the injectivity of the equivalences and of the
library combinators (`Function.Embedding.trans`).

## Choices

1. **Alphabet size in unary.** `Problem.size` charges `alphabetSize` (the alphabet is
   written out letter by letter, Problem.NOTES.md item 9), so the encoding writes it in
   unary. A binary encoding would make `Problem.size` exponential in the encoding
   length and break `size_le_enc`.
2. **Binary numbers.** Everything that `Problem.size` measures by `bitLen` (variables,
   letter indices, `k`) is written in binary with `encNat`, so that each such number
   costs `Θ(bitLen)` bits.
3. **Ill-formed inputs are encoded too.** `enc` is defined on every
   `Problem.Instance`, including those that `Problem.IsYes` rejects as ill-formed
   (letters out of the alphabet, empty SREs or disjunctions, arity mismatch, a CRPQ
   instance whose query does not have exactly one disjunct). The encoding does not
   depend on the fixed part `q`; the same `enc` is used for both problems.
4. **Not surjective.** Not every bit string encodes an instance; this is allowed by
   `PiPHard`, which only needs an embedding.
5. **Size bounds.** Linear in both directions (degree `d = 1`):
   * `enc_le`: `(enc I).length ≤ 96 · size I`, hence `enc_length_le` with `c = 96`,
     `d = 1`;
   * `le_enc`: `size I ≤ (enc I).length + 1`, hence `size_le_enc` with `c = 1`, `d = 1`.

   They are proved layer by layer (factor, SRE, atom, CRPQ, instance), using
   `(encNat m).length = Nat.size m` and `Nat.size m ≤ bitLen m ≤ Nat.size m + 1`.
6. **Library declarations used in the statement.** `Cslib.Complexity.PiPHard 2 enc B`
   (`CslibFrontier/Computability/Complexity/Classes/PH/Reduction.lean`) means that every
   problem in `Π₂` (with any encoding of its instances) reduces to `B` by a
   polynomial-time many-one reduction computed on the encodings. This matches the
   paper's "Π^p_2-hard under polynomial-time reductions".
