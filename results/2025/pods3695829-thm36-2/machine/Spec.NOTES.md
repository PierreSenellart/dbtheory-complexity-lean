# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.6(2) of the paper ("WhyMultiplicity_NR[Dat] is PSPACE-complete in
data complexity") as `MainStatement`: for every Datalog query `q : Problem.Param`, the set of
yes-instances of `WhyMultiplicity_NR[q]` is in `Cslib.Complexity.PSPACE Spec.enc`, and for some
`q` it is `Cslib.Complexity.PSPACEHard Spec.enc`. The query `q` is the fixed part and is not
encoded; only the instance `(D, t̄, (D', μ))` is.

## Building blocks (all from cslib-frontier)

* `encNat`: a natural number as its binary digits, least significant first (`Nat.bits`).
  `0` is the empty word. Length: `Nat.size n`.
* `frame w`: each bit `b` of `w` becomes `true, b`, followed by a terminating `false`.
  Length: `2 * |w| + 1`. Framing makes concatenations uniquely decodable.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* `encList e [a₁, …, aₙ] = frame (e a₁) ++ … ++ frame (e aₙ)`.
* `encBits`: a bit list encoded as itself.

These are the encodings the library's manual asks clients to reuse (binary `encNat`, `encPair`,
`encList`, `encBits`).

## Encoding of the instance

* **Fact** (`Spec.encFact`): `P(c₁, …, cₙ)` is the pair `(P, [c₁, …, cₙ])` encoded with
  `encPair encNat (encList encNat)`: predicate name and constants in binary.
* **Finite set** (`Spec.encFinset e`): a `Finset α` is mapped through the element encoding `e`
  to a set of bit words, these words are sorted in the lexicographic order of `List Bool`
  (Mathlib's `LinearOrder (List Bool)`, with `false < true`), and the sorted list is written with
  `encList encBits` (each word framed). Choice: a `Finset` has no canonical enumeration, so
  sorting by the element codes gives a computable, canonical word for each set; injectivity
  follows because the sorted list has the set of codes as its elements and `e` is injective.
* **Bag pair** (`Spec.encBagPair`): `(α, k)` as `encPair encFact encNat`, i.e. the encoded fact
  followed by `k` in binary (as the paper requires, multiplicities are in binary).
* **Instance** (`Spec.enc`): the triple `(D, t̄, bag)` encoded with
  `encPair (encFinset encFact) (encPair (encList encNat) (encFinset encBagPair))` — the database
  as a set of facts, the tuple as a list of binary constants, the bag as a set of pairs `(α, k)`
  exactly as the input is given in `Problem.Instance` (a set of pairs; no
  well-formedness is imposed by the encoding — ill-formed instances are encoded too and are
  no-instances by `Problem.IsYes`).

The encoding is a `Function.Embedding`; injectivity is proved from the injectivity of the
building blocks. It is a computable definition (`Finset.sort` on the codes is executable).

## Size bounds

Write `|·|` for word length and `numSize n = max 1 (Nat.size n)` (Problem.lean).

* `|encFact f| = 2·size(P) + 1 + Σ (2·size(cᵢ) + 1)`, hence
  `|encFact f| ≤ 3 · Fact.size f` and `Fact.size f ≤ |encFact f| + 1`.
* `|encFinset e s| = Σ_{x ∈ s} (2·|e x| + 1)` (`Spec.length_encFinset`).
* `enc_length_le` holds with `c = 30`, `d = 1`: `|enc i| ≤ 30 · (size i + 1)`.
* `size_le_enc` holds with `c = 1`, `d = 1`: `size i ≤ |enc i| + 1`.

So the encoding length and `Problem.size` are linearly related; in particular the numbers
(constants, predicate names, multiplicities) are in binary on both sides.

## Other choices

* `MainStatement` is the definition required by the task, verbatim, at top level.
* No well-formedness of the query or instance is encoded or assumed; the class membership and
  hardness are about the set `{i | Problem.IsYes q i}` over all instances.
