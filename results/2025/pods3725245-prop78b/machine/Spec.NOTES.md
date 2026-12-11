# Notes on `Spec.lean`: statement of Proposition 7.8 (second language)

`MainStatement` is `Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}`: every problem in
`NP`, under any encoding of its instances, reduces in polynomial time (many-one, by maps
computable in polynomial time in the library's multi-tape Turing machine model) to the
yes-instances of `RES_set(abcd|bef)`, whose instances are encoded by `Spec.enc`. This is the
claim of Proposition 7.8 (conference version) / Proposition 7.12 (full version) for the language
`abcd|bef`. The statement is defined only. It is neither proved nor assumed.

## The encoding `Spec.enc`

The encoder reuses the library's standard building blocks from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`:

- `encNat n = n.bits`: binary, least significant bit first. It has `Nat.size n` bits, so `0` is
  the empty word.
- `frame w`: each bit `b` of `w` becomes `[true, b]`, followed by the terminator `false`. The
  framed word has length `2|w| + 1` and is self-delimiting.
- `encPair e₁ e₂ (x, y) = frame (e₁ x) ++ e₂ y`.
- `encList e l`: the concatenation of the framed encodings of the elements of `l`.

Built from these:

| Object | Encoding |
|---|---|
| Letter `x ∈ {a,…,f}` | `encLetter`: a fixed 3-bit code (`a = 000`, `b = 001`, `c = 010`, `d = 011`, `e = 100`, `f = 101`). |
| Fact `(v, x, v')` | `encFact = encPair encNat (encPair encLetter encNat)`, i.e. `frame(bin v) ++ frame(code x) ++ bin v'`. |
| Database `D` | `encDb D = encList encFact (dbList D)`: the facts of `D`, each one framed and listed once, in increasing order of `factKey`. |
| Instance `(D, k)` | `enc i = encPair encDb encNat (i.db, i.k)`: `frame(encDb D) ++ bin k`. |

### Choices

- **Canonical order of a finite set.** A `Finset` has no order of its own, but a computable
  injective encoding needs a canonical list. `dbList D` is `Finset.sort` (merge sort, computable)
  for the total order `FactLE s t :⇔ factKey s ≤ factKey t`. Here
  `factKey (v, x, v') = Nat.pair v (Nat.pair (letterIdx x) v')`, with `letterIdx a = 0, …, f = 5`.
  `factKey` is injective, so `FactLE` is antisymmetric and the sorted list is determined by `D`.
  The key is used only to order the facts. It is not part of the encoded word.
- **Letters.** The alphabet is fixed, so a fixed-length 3-bit code is used, framed inside the
  fact encoding.
- **Numbers in binary.** Node identifiers and the threshold `k` are written in binary, which
  matches `Problem.size` (it charges `binLen` for each of them). The threshold is the last
  component, so it is not framed.
- **Library encodings.** The library's encoding combinators are used, rather than a new ad hoc
  format, so the encoding is the library's usual encoding of the same data: a pair of a sorted
  list of `(ℕ × (letter × ℕ))` triples and a natural number.
- **Injectivity.** Injectivity comes from the prefix-freeness of `frame`, through the library's
  injectivity of `encPair` and `encList`, together with `(dbList D).toFinset = D`.
- **Computability.** Every piece (`Nat.bits`, `frame`, `Finset.sort`, `Nat.pair`) is computable.
  `scripts/CheckSpec.lean` compiles a definition that calls `Spec.enc`, and `#eval` on sample
  instances produces bit strings.

## Size bounds

Write `S = Problem.size i`. The bounds are linear, proved with `d = 1`:

- `enc_length_le` (`c = 19`): one framed fact has length at most `9 · (factSize t + 1)`, because
  `Nat.size n ≤ binLen n` and `binLen ≥ 1`. So `|enc i| = 2·Σ_t(2|encFact t| + 1) + 1 + size k`
  is at most `18·S + 1 + binLen k ≤ 19·(S + 1)`.
- `size_le_enc` (`c = 1`): `factSize t + 1 ≤ 2|encFact t| + 1`, because
  `binLen n ≤ Nat.size n + 1`, and `binLen k ≤ size k + 1`. So `S ≤ |enc i| ≤ |enc i| + 1`.

The proofs use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
`scripts/check.sh` prints `CHECK PASSED`.
