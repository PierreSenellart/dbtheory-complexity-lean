# Notes on Spec.lean

`Spec.lean` states Theorem 6.1 of the paper (Theorem 4 of the full version):
for every odd `k ≥ 1`, k-Counterfactual Explanation(ℝ, D₁), restricted to
inputs with `|S⁺| = |S⁻| = (k + 1)/2`, is NP-complete.

```lean
def MainStatement : Prop :=
  ∀ q, Cslib.Complexity.NPComplete Spec.enc {i | Problem.IsYes q i}
```

`q` ranges over `Problem.Param = {k : ℕ // Odd k}`. `k` is fixed for each problem
and is not part of the encoded input. `Cslib.Complexity.NPComplete` is the
library's notion: the problem is in `NP` (it has a polynomial-time verifier with
polynomial-length certificates, both measured against `Spec.enc`), and every
problem in `NP`, under any encoding, reduces to it by polynomial-time many-one
reductions computed by multi-tape Turing machines.

## The encoding `Spec.enc`

An instance `i : Problem.Instance` is first mapped to the tuple
`(S⁺, S⁻, x̄, ℓ) : List (List ℚ) × List (List ℚ) × List ℚ × ℚ` (`Spec.toData`,
which is injective). That tuple is then encoded with the library's standard
combinators from `Turing.MultiTapeTM`:

| Component | Encoder | Bits |
|---|---|---|
| rational `q` | `encRat` | the reduced numerator `q.num` in signed binary (`encIntBin`, `Nat.size |num| + 1` bits), framed, followed by the denominator `q.den` in binary (`encNat`). Length is `2·size|num| + size(den) + 3`. |
| vector `v : List ℚ` | `Spec.encVec = encList encRat` | the concatenation of the framed encodings of its entries (each element costs `2·|enc a| + 1` bits). |
| set of vectors `S : List (List ℚ)` | `Spec.encVecList = encList encVec` | the concatenation of the framed encoded vectors. |
| tuple | `Spec.encData = encPair encVecList (encPair encVecList (encPair encVec encRat))` | nested framed pairs: framed `S⁺`, then framed `S⁻`, then framed `x̄`, then `ℓ`. |

`Spec.enc i = encData (toData i)`. It is injective because every combinator is
an embedding (`encPair`, `encList` and `encRat` are `↪ List Bool` in the
library). It is a computable definition.

### Choices

- **Library combinators.** The encoding uses the library's own encoders
  (`encRat`, `encList`, `encPair`). These are the encoders for which the library
  supplies polynomial-time primitives, and `RationalIntegerProgram.enc` encodes
  rational data in the same way.
- **Rationals in binary, reduced form.** Each rational is encoded by the reduced
  numerator and denominator that Lean's `ℚ` stores, both in binary. This matches
  `Problem.ratSize`, which also measures the reduced fraction. Numbers are never
  encoded in unary.
- **No separate dimension field.** As in `Problem.Instance`, the dimension `n` is
  not encoded separately. It is the length of `x̄`, which the encoding of `x̄`
  determines. Ill-formed inputs (vectors of the wrong length, repeated vectors,
  wrong cardinalities, `ℓ ≤ 0`, …) still get an encoding. They are no-instances
  of `Problem.IsYes`, as Problem.NOTES.md explains.
- **Sets as lists.** `S⁺` and `S⁻` are encoded as the lists that
  `Problem.Instance` stores, in their given order. The encoding is injective on
  instances (lists), not on the sets they denote, matching `Problem.Instance`.
- **The parameter `k` is not encoded.** It is the fixed part of the problem, and
  `MainStatement` quantifies over it outside `NPComplete`.

## Size bounds

Both bounds are linear (`d = 1`):

- `Spec.enc_length_le` with `c = 29`: `|encRat q| ≤ 3·ratSize q`; the vector
  encoding is at most `6·vecSize v`; the list-of-vectors encoding is at most
  `13·vecListSize S` (this uses `vecSize v ≥ 1`); with the pair framing,
  `|enc i| ≤ 26·size i + 3 ≤ 29·(size i + 1)`.
- `Spec.size_le_enc` with `c = 3`: `ratSize q ≤ |encRat q|`,
  `vecSize v ≤ |encVec v| + 1`, `vecListSize S ≤ |encVecList S| + 1`, so
  `size i ≤ |enc i| + 3 ≤ 3·(|enc i| + 1)`.

So `Problem.size` and the length of `Spec.enc` are polynomially (in fact
linearly) equivalent. All supporting lemmas are proved in Spec.lean without
`sorry` and use only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). `MainStatement` is only stated: Spec.lean neither proves nor
assumes it.
