# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.1, item 2 of Standke & Kimelfeld (PODS 2025) for the problems
of `Problem.lean`: `MainStatement` is the definition given in the task, verbatim. This file
describes the encoding `Spec.enc` of the instances and the choices made in it.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

It is built only from the library's encodings (`Turing.MultiTapeTM`):

* `frame w` writes each bit `b` of `w` as `[true, b]` and ends with `[false]`
  (length `2|w| + 1`); it makes a word self-delimiting.
* `encNat n = n.bits`: binary, least significant bit first, no trailing zero (`0 ↦ []`).
* `encIntBin z = decide (z < 0) :: encNat |z|`: a sign bit followed by the magnitude in binary.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
* `encList e [a₁, …, aₖ] = frame (e a₁) ++ … ++ frame (e aₖ)`.

The encoding has three layers:

1. **Fact** `R(a₁, …, aₖ)` (`Problem.Fact = ℕ × List ℤ`):
   `Spec.encFact = encPair encNat (encList encIntBin)`, that is
   `frame (bits R) ++ frame (encIntBin a₁) ++ … ++ frame (encIntBin aₖ)`.
   The arity is implicit in the number of framed constants.
2. **Finite set of facts** (`Finset Problem.Fact`): `Spec.sortedFacts s` lists the facts of
   `s` in increasing order of their codes, the order on codes being the lexicographic order
   on `List Bool` (with `false < true`) given by Mathlib's `LinearOrder (List Bool)`
   (`Spec.FactLE`). Since `encFact` is injective, this is a linear order on facts, so every
   finite set has exactly one listing; the list is then encoded with `encList encFact`.
3. **Instance** `(Dⁿ, Dˣ, f)`:
   `enc I = encPair (encList encFact) (encPair (encList encFact) encFact)
   (sortedFacts Dⁿ, sortedFacts Dˣ, f)`, i.e.
   `frame (encList encFact Dⁿ) ++ frame (encList encFact Dˣ) ++ encFact f`.

Injectivity (needed for `↪`) follows from the injectivity of the library's pair and list
encodings and from `Finset.sort_toFinset` (a sorted listing determines the set).

The encoder is computable: `Finset.sort` is merge sort on a representative of the underlying
multiset, and the comparison of codes is decidable. `#eval Spec.enc …` runs.

### Choices

* **Library encodings.** The encodings of naturals, integers, pairs and lists are the
  library's (`encNat`, `encIntBin`, `encPair`, `encList`), so that the encoding is
  the standard one of the machine model used by `ComputableInPolyTimeWithOracle` and
  `bitGraph`, and is written down by an evident linear-time transducer from a listing of the
  instance.
* **Numbers in binary.** Relation names and constants are written in binary (sign-magnitude
  for constants), matching `Problem.size`, which counts the binary lengths of the relation
  name and of the constants with a sign bit (Problem.NOTES.md, item 10).
* **Canonical order of sets.** `Dⁿ` and `Dˣ` are finite sets; they are written as lists
  sorted by the codes of their facts. Sorting by codes (instead of, e.g., a product order on
  `ℕ × List ℤ`) gives a linear order without introducing an instance on `Problem.Fact`
  that would clash with Mathlib's order instances on products. The order is computable in
  polynomial time (comparison of bit strings), so writing the canonical listing of a set
  given in any order is a polynomial-time operation.
* **The three components are kept separate.** The endogenous facts, the exogenous facts and
  the fact `f` are three fields, as in `Problem.Instance`; illegal inputs (a fact `f` not in
  `Dⁿ`, overlapping `Dⁿ` and `Dˣ`, facts not over the schema) are encodable, and
  `Problem.count` is `0` on them, as `Problem.lean` specifies.
* **The schema is not encoded**: it is part of the fixed part (`Problem.Param`), not of
  the instance.

## Size bounds

* `Spec.length_encFact`: `|encFact f| = 2·size(R) + 1 + Σᵢ (2·(size|aᵢ| + 1) + 1)`, where
  `size` is `Nat.size` (binary length, `0` for `0`). Since `Nat.size n ≤ bitLen n ≤ Nat.size n + 1`
  (`Spec.size_le_bitLen`, `Spec.bitLen_le`), `|encFact f| ≤ 3·factSize f`
  and `factSize f ≤ |encFact f| + 1`.
* `Spec.length_enc`: `|enc I| = 2·Σ_{g∈Dⁿ}(2|encFact g| + 1) + 1 + 2·Σ_{g∈Dˣ}(2|encFact g| + 1) + 1 + |encFact f|`.
* `Spec.enc_length_le`: `|enc I| ≤ 16·(size I + 1)` (`c = 16`, `d = 1`).
* `Spec.size_le_enc`: `size I ≤ |enc I| + 1` (`c = 1`, `d = 1`).

Both are proved in full; the encoding length and `Problem.size` are linearly related.

## The statement

`MainStatement` is, verbatim, the definition required by the task: for every case `c`
(a pair `(Q, α)` with `Q` self-join-free, safe, not q-hierarchical, and
`α ∈ {Avg} ∪ {Qnt_q ∣ q ∈ (0,1) ∩ ℚ}`), there is a value `q` of the fixed part with
`caseOf q = c` (so a schema and a localized value function `τ` computable in polynomial time,
per `Problem.Param`) such that `Problem.count q` is `#P`-hard under polynomial-time Turing
reductions: every function in `#P`, under any encoding of its instances, is computable in
polynomial time (output in binary, `encNat`) by an oracle machine whose oracle is the bit
graph of `Problem.count q` with the instances encoded by `Spec.enc`, i.e. the set of words
`encPair Spec.enc encNat (I, i)` such that bit `i` of `Problem.count q I` is `1`.

`Problem.count q I` is the natural-number code `ratCode` of the rational
`Shapley(f, α ∘ τ ∘ Q)[D]` defined in `Problem.lean`; the transformation between the
rational and its code, in both directions, is the one described in Problem.NOTES.md.

The statement only expresses the hardness half of "FP^#P-complete", as dictated by the
form of `MainStatement`.
