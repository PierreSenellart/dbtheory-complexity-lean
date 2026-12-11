# Notes on `Spec.lean` (Lemma 5.4 of Standke & Kimelfeld)

## The statement

`MainStatement` is the definition required by the task, unchanged. For every fixed aggregate
query `q : Problem.Param` (`Avg ∘ τ_ReLU ∘ Q_xyy`, or `Qnt_q ∘ τ_{>0} ∘ Q_xyy` with
`q ∈ (0,1)_ℚ`), every function `f ∈ #P`, under any encoding `enc` of its instances, is computable
in polynomial time by an oracle machine whose oracle is the bit graph of `Problem.count q`. That
bit graph is the set of words `encPair Spec.enc encNat (I, i)` for which bit `i` of
`Problem.count q I` is 1. The machine writes its output in binary (`encNat`). The statement
covers the hardness half of "FP^#P-complete". How the rational Shapley value maps to the natural
number `Problem.count q I` (`Nat.pair` of the zigzag-coded numerator and the denominator) is
documented in `Problem.NOTES.md`. That map can be computed in polynomial time in both directions.

## The encoding `Spec.enc`

Every building block is a standard encoding from cslib-frontier
(`Turing.MultiTapeTM`). Only the canonical ordering of finite sets is new.

1. **Rational constants: `encRat`.** The library's encoding of `r = num/den` (lowest terms) is
   the framed pair `encPair encIntBin encNat (num, den)`. Here `encIntBin` is a sign bit followed
   by the binary digits of `|num|`, and `encNat` gives the binary digits of `den`. Its length is
   `2·size|num| + size den + 3`.
2. **Facts: `Spec.encFact`.** A fact is first mapped injectively to `(ℚ × ℚ) ⊕ ℚ`
   (`R(a,b) ↦ inl (a,b)`, `S(b) ↦ inr b`). It is then encoded with the library's tagged sum
   `encSum (encPair encRat encRat) encRat`. The result is one tag bit (`false` for `R`, `true`
   for `S`) followed by the encoded constants, with `a` framed before `b` for `R`.
3. **Finite sets of facts: `Spec.encFactSet`.** A `Finset` is a quotient, so a computable
   injective encoding has to list its elements in a canonical order. Facts are ordered by the
   lexicographic order of their `encFact` codes (`Spec.factLinearOrder`, i.e.
   `LinearOrder.lift'` of Mathlib's lexicographic linear order on `List Bool`). The set is
   listed with `Finset.sort` (`Spec.sortedFacts`) and encoded with the library's `encList encFact`,
   which concatenates the framed element codes. The sorted list determines the set
   (`Finset.sort_toFinset`), so the encoding is injective. Each word has exactly one sorted
   listing, so a decoder can also check canonicity.
4. **Instances: `Spec.enc`.** An instance is the triple `(endo, (exo, fact))`, encoded with the
   library's framed pairs: `encPair encFactSet (encPair encFactSet encFact)`.

Framing (`frame w`: each bit `b` becomes `true b`, followed by the terminator `false`) makes
every component self-delimiting. The encoding uses only the library's pair, list, sum,
integer and natural-number codecs, so it is a standard, polynomial-time decodable encoding.
That matters because the oracle's language `bitGraph Spec.enc (Problem.count q)` is defined
through it. The instance carries no proofs that `fact ∈ endo` or that `endo` and `exo` are
disjoint. Every word that encodes a triple is therefore an instance, and `Problem.count` is 0
on invalid ones, as `Problem.NOTES.md` explains.

## Size bounds (proved)

- `encRat`: `ratSize r ≤ |encRat r| ≤ 3·ratSize r`.
- `encFact`: `factSize x ≤ |encFact x| ≤ 6·factSize x`.
- `encFactSet`: `|encFactSet s| = Σ_{x∈s} (2|encFact x| + 1)`. This gives
  `Σ factSize ≤ |encFactSet s| ≤ 13·Σ factSize`.
- `enc`: `|enc I| = 2|encFactSet endo| + 1 + 2|encFactSet exo| + 1 + |encFact fact|`.

So `enc_length_le` holds with `c = 28, d = 1`, and `size_le_enc` holds with `c = 1, d = 1`
(`Problem.size I ≤ |enc I|`). The encoding length and `Problem.size` are linearly related.

## Choices

- The order on facts is the order of their codes, not an order on `ℚ`. This keeps sorting
  computable and the canonical form checkable directly on bit strings.
- `endo` comes first, then `exo`, then the distinguished fact. The order of the components is
  arbitrary.
- The definitions are computable: `#eval` on `Spec.enc` runs, and the check script compiles a
  definition that uses it.
