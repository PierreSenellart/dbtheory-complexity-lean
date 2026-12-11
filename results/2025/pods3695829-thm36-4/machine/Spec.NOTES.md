# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.6, item 4, of Calautti, Livshits, Pieris, Schneider, *Below and
Above Why-Provenance for Datalog Queries* (PODS 2024): for each C ∈ {Dat, LDat},
WhyMultiplicity_UN[C] is NP-complete in data complexity. `MainStatement` is the required
definition, unchanged. Its two conjuncts are:

- **membership:** for every fixed part `q : Problem.Param`, i.e. every class C and every
  well-formed Datalog query Q from C, the set of yes-instances is in `NP Spec.enc`;
- **hardness:** for every case `c : Problem.Case` (Dat or LDat), some fixed part `q` with
  `Problem.caseOf q = c` makes the yes-instances `NPHard Spec.enc`. This is hardness under
  polynomial-time many-one reductions from every NP problem, whatever its encoding.

`NP` and `NPHard` come from cslib-frontier (`Cslib.Complexity`, modules
`CslibFrontier.Computability.Complexity.Classes.NP` and `…Complexity.Reduction`). Both are
relative to the encoding `Spec.enc` of the instances. The query is the fixed part and is not
encoded. Only the instance `(D, t̄, (D′, μ))` is.

## The encoding `Spec.enc`

The encoding is built only from the library's standard encodings in
`Turing.MultiTapeTM` (`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings`):

- `encNat`: a natural number as its binary digits, least significant first (`Nat.bits`).
  `0` is the empty string. It has length `Nat.size n`.
- `frame w`: each bit `b` of `w` becomes `true, b`, followed by a terminating `false`. It has
  length `2|w| + 1` and is self-delimiting.
- `encList e`: a list as the concatenation of its framed element codes.
- `encBits`: a bit string as itself.
- `encPair e₁ e₂`: a pair as the framed first component followed by the second component.

From these pieces:

1. **Facts** (`Spec.encFact`). `R(c₁, …, cₙ)` is encoded as
   `encPair encNat (encList encNat) (R, [c₁, …, cₙ])`. This gives the predicate name in
   binary and then the list of constants, each in binary.
2. **Finite sets** (`Spec.encFinset e`). A `Finset` has no canonical element order, and an
   encoder has to be a function of the set. Each element is encoded with `e`, and the codes
   are sorted (`Finset.sort`) in Mathlib's lexicographic order on `List Bool`: `false < true`,
   and a proper prefix comes first. The sorted list of codes is then encoded with
   `encList encBits`. The sorted list determines the set of codes, and hence the set, because
   `e` is injective. Sorting is merge sort, so the encoder is computable.
3. **Instances** (`Spec.enc`). The instance `⟨D, t̄, bag⟩` is encoded as the nested pair
   `encPair (encFinset encFact) (encPair (encList encNat) (encFinset (encPair encFact encNat)))`
   applied to `(D, t̄, bag)`. In order, this is:
   - the database `D`, as a set of facts;
   - the tuple `t̄`, as a list of constants in binary;
   - the bag, as the set of its pairs `(α, k)`, each encoded as the framed code of the fact
     `α` followed by `k` in binary (as the paper states, μ is given in binary).

Injectivity follows from the injectivity of the library encodings, the injectivity of
`encFinset` described above, and the injectivity of `Instance ↦ (db, tuple, bag)`
(`Spec.toTriple_injective`).

### Choices

- **Library encodings.** The library already has standard, self-delimiting encodings with
  polynomial-time capabilities (`PairEncoding`, `ListEncoding`). We use those instead of a new
  token alphabet.
- **Binary numbers.** Predicate names, constants and multiplicities are all in binary, as in
  `Problem.size`. Multiplicities in particular must not be in unary, since the paper gives μ in
  binary.
- **Canonical order for sets.** We order by the lexicographic order of the codes, not by a
  separately defined order on facts. Any canonical order gives an encoding that is computable
  from the set, and this one needs no new order instance on `Problem.Fact`.
- **Invalid instances are encoded too.** The encoding is defined on all of `Problem.Instance`,
  including inputs that violate `Problem.ValidInput`, e.g. facts of the wrong arity, or bag
  pairs outside `D` or with `k = 0`. Those are no-instances of every problem of the family (see
  `Problem.NOTES.md`, item 7).

## Size bounds

`Spec.length_enc` computes the exact length:

`|enc i| = 2·Σ_{f∈D}(2|encFact f|+1) + 1 + 2·Σ_{c∈t̄}(2·size c + 1) + 1 + Σ_{(α,k)∈bag}(2(2|encFact α| + 1 + size k) + 1)`

with `|encFact f| = 2·size(pred) + 1 + Σ_c (2·size c + 1)`. Since
`Nat.size n ≤ binLen n ≤ Nat.size n + 1`, the following hold:

- `|encFact f| ≤ 2·Fact.size f` and `Fact.size f ≤ 2·|encFact f|`;
- `enc_length_le`: `|enc i| ≤ 10·(size i + 1)`, so `c = 10, d = 1`;
- `size_le_enc`: `size i ≤ 2·(|enc i| + 1)`, so `c = 2, d = 1`.

The encoding length and `Problem.size` are therefore linearly related. Both bounds are proved
in full, using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Other remarks

- The comment above `MainStatement` is a plain comment (`/- … -/`), not a docstring, because
  the definition has to begin with `open Cslib.Complexity in` exactly as specified.
- `MainStatement` is neither proved nor assumed anywhere.
