# Notes on `Spec.lean`

`Spec.lean` states Theorem 4.1 (2) of Standke and Kimelfeld, *Tractability Frontiers of the
Shapley Value for Aggregate Conjunctive Queries*, for the problems of `Problem.lean`. It
contains the encoding `Spec.enc` of the instances as bit strings, the two polynomial bounds
relating code length and `Problem.size`, and the dictated definition `MainStatement`.

## The statement

`MainStatement` is the dictated definition. For every case `c = (Q, α)`, where `Q` is a safe
CQ without self-joins that is not all-hierarchical and `α ∈ {Min, Max, CDist}`, there is a
value `q` of the fixed part with `Problem.caseOf q = c`. That value consists of a schema `S`,
`Q` over `S`, `α`, and a localized value function `τ` that is computable in polynomial time.
For this `q`, `Problem.count q` is `#P`-hard under polynomial-time Turing reductions: for
every type `α`, every encoding `enc` of `α`, and every `A ∈ SharpP enc`, `A` is computable in
polynomial time (with output in binary, `encNat`) by an oracle machine. The machine queries
the language `bitGraph Spec.enc (Problem.count q)`, which contains the code
`encPair Spec.enc encNat (I, i)` exactly when bit `i` of `Problem.count q I` is `1`.

This is the hardness half of "FP^#P-complete" in the paper's sense: computing the Shapley
value is `#P`-hard under polynomial-time Turing reductions. The task fixes this form, and
`Spec.lean` adds nothing to it.

`Problem.count` returns the natural number `encodeRat` of the Shapley value on valid
instances, and `0` on invalid ones. `Problem.NOTES.md` gives the polynomial-time
transformation between this number and the rational value.

## The encoding `Spec.enc`

The encoding is built from the library's encodings in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings`:

- `encNat n = Nat.bits n`: binary, least significant digit first, so `0` is the empty word;
- `frame w`: each bit `b` of `w` becomes `true, b`, followed by the terminator `false`, so
  `|frame w| = 2|w| + 1`;
- `encList e [a₁, …, aₖ] = frame (e a₁) ++ … ++ frame (e aₖ)`;
- `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`;
- `encBits w = w`;
- `encOfEquiv e enc`: the encoding through an equivalence `e`.

The levels of the encoding are:

1. **Fact** (`Spec.encFact`). `R(a₁, …, aₖ)` is the pair `(R, [a₁, …, aₖ])` (by the
   equivalence `Spec.factEquiv`), encoded by `encPair encNat (encList encNat)`. The result is
   `frame (bits R) ++ frame (bits a₁) ++ … ++ frame (bits aₖ)`. The arity is not written
   down: it is the number of framed items after the relation name.

2. **Set of facts** (`Spec.encFactSet`). A `Finset Fact` has no order of its own, so it is
   written in a canonical order. Each fact is mapped to its code, the codes are sorted in
   increasing lexicographic order of `List Bool` (Mathlib's `List.instLinearOrder`, with
   `false < true`; `Spec.sortedCodes`), and the sorted list of codes is encoded by
   `encList encBits`, as the concatenation of the framed codes. Each set has a single code.
   Injectivity follows from `Finset.sort_toFinset` and from the injectivity of `encFact`
   (`Spec.sortedCodes_injective`). Sorting makes the encoder computable (`Finset.sort` is
   computable) and lets it run in polynomial time, since sorting `m` words takes polynomially
   many comparisons.

3. **Instance** (`Spec.enc`). The instance `(Dⁿ, Dˣ, f)` is the triple
   `(Dⁿ, (Dˣ, f))` (by `Spec.instanceEquiv`), encoded by
   `encPair encFactSet (encPair encFactSet encFact)`. The result is
   `frame (code Dⁿ) ++ frame (code Dˣ) ++ code f`.

The encoding only writes the instance down. It does not check validity: invalid instances
(facts not over the schema, `Dⁿ ∩ Dˣ ≠ ∅`, or `f ∉ Dⁿ`) have codes too, and `Problem.count`
is `0` on them. The schema is part of the fixed part and is not encoded.

Decoding takes polynomial time. Split the word into its frames, decode each fact code into
its framed binary numbers, and rebuild the sets. Comparing a decoded word with the
re-encoding of its decoded instance shows whether the word is a code. Words that are not
codes are never in `bitGraph Spec.enc g`.

### Choices

- **Binary numbers.** Relation names and constants are written in binary, as in
  `Problem.size` (`binLen`). The two measures therefore agree up to constant factors.
- **Framing.** Framing, rather than a separator alphabet, keeps the code over `Bool` and
  reuses the library's encodings. Every level is self-delimiting.
- **Canonical order of sets.** The order is the lexicographic order of the fact codes, not an
  order on facts. This avoids defining an order on `Fact`, and the order is easy to compute
  from the codes themselves.
- **Order of the components.** The order `Dⁿ, Dˣ, f` follows the fields of
  `Problem.Instance`.

## Length bounds

Write `|f|` for `Problem.factSize f`, and use `n.size = |bits n|`, which satisfies
`size n ≤ binLen n ≤ size n + 1` (`Spec.size_le_binLen`, `Spec.binLen_le_size`).

- `|encFact f| = 2·size R + 1 + Σᵢ (2·size aᵢ + 1)` (`Spec.length_encFact`). This is at most
  `3·|f|` (`Spec.length_encFact_le`) and at least `|f| − 1` (`Spec.factSize_le`).
- `|encFactSet s| = Σ_{f ∈ s} (2·|encFact f| + 1)` (`Spec.length_encFactSet`, which uses
  `Finset.sort_eq`). This is at most `7·Σ_{f∈s} |f|` and at least `Σ_{f∈s} |f|`.
- `|enc I| = 2·|encFactSet Dⁿ| + 1 + 2·|encFactSet Dˣ| + 1 + |encFact f|`
  (`Spec.length_enc`).

Hence:

- `Spec.enc_length_le`: `|enc I| ≤ 16·(size I + 1)`, with `c = 16` and `d = 1`;
- `Spec.size_le_enc`: `size I ≤ |enc I| + 1`, with `c = 1` and `d = 1`.

Both are proved in full. `#print axioms` shows only `propext`, `Classical.choice`, and
`Quot.sound`.
