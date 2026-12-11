# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.4, item (2) of Calautti, Livshits, Pieris and Schneider, *Below and
Above Why-Provenance for Datalog Queries* (PODS 2024): for each PT ∈ {ALL, NR, UN},
WhyMinimal_PT[LDat] is NL-complete in data complexity.

## The statement

`MainStatement` is the required definition, verbatim:

- **Membership:** for every value `q : Problem.Param` of the fixed part (a class PT together with a
  well-formed linear Datalog query (Σ, R)), the yes-instances `{i | Problem.IsYes q i}` are in
  `Cslib.Complexity.NL Spec.enc`. That class is decided by one nondeterministic multitape Turing
  machine with a binary alphabet, using `c · (log₂ n + 1)` work-tape cells on encoded inputs of
  length `n`, with every branch halting.
- **Hardness:** for every case `c : Problem.Case` (ALL, NR, UN) there is a value `q` with
  `Problem.caseOf q = c` whose problem is `Cslib.Complexity.LogSpaceHard NL Spec.enc`. This means
  every NL problem, under any encoding, reduces to it by logspace many-one reductions.

"Data complexity" corresponds to the split between `Problem.Param` (fixed: PT, Σ, R) and
`Problem.Instance` (measured: D, t̄, D′). Only the instance is encoded and measured. The
query is fixed before the machine is chosen.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

It is built only from the library's combinators in `Turing.MultiTapeTM`:

- `frame w` writes each bit `b` of `w` as `true, b` and ends with `false`. This makes a word
  self-delimiting at a factor of 2 plus 1.
- `encNat n` is the binary representation of `n`, least significant bit first (`Nat.bits`).
  It has `Nat.size n` bits, so `0` is the empty word.
- `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.
- `encList e [a₁, …, aₖ] = frame (e a₁) ++ … ++ frame (e aₖ)`.
- `encBits` is the identity on `List Bool`.

The encoding is built in three layers:

1. **Facts** (`Spec.encFact`). A fact `R(c₁, …, cₙ)` with predicate `R = name/arity` is encoded as
   `encPair encNat (encPair encNat (encList encNat)) (name, arity, [c₁, …, cₙ])`. That is the framed
   binary name, then the framed binary arity, then each constant in binary, framed. The arity is
   stored explicitly even for well-formed facts, because `Problem.Fact` allows any argument list
   and the encoding has to be injective on all of `Problem.Instance`.
2. **Finite sets of facts** (`Spec.encFactSet`). A `Finset Fact` has no intrinsic order, so it is
   turned into a list canonically:
   - map each fact to its code `encFact f`;
   - sort the codes in Mathlib's lexicographic order on `List Bool` (`List.instLinearOrder`, with
     `false < true`), using `Multiset.sort` (`Spec.factCodes`);
   - encode the sorted list of codes with `encList encBits`, so that each code is framed.

   This is computable, and it is injective because `Multiset.sort` returns a list whose multiset is
   the image of the set (`Spec.factCodes_coe`), and `encFact` is injective. Each fact appears
   exactly once, since the codes of distinct facts are distinct.
3. **Instances** (`Spec.enc`). The instance `(D, t̄, D′)` is encoded as
   `encPair encFactSet (encPair (encList encNat) encFactSet) (D, t̄, D′)`. That is the framed
   encoding of `D`, then the framed list of the binary constants of `t̄`, then the encoding of `D′`.

Instances that violate the input conditions are encoded like any other instance. These include
ill-formed facts, facts over predicates outside edb(Σ), a tuple of the wrong length or with
constants outside dom(D), and D′ ⊄ D. `Problem.IsYes` makes them no-instances, as
Problem.NOTES.md explains. No separate syntax check is placed in the encoding.

### Choices

- **Library combinators only.** No new framing scheme is defined. Injectivity follows from the
  library's injectivity proofs for `encPair` and `encList`.
- **Binary numbers.** Names, arities and constants are encoded in binary. This matches
  `Problem.size`, which counts each number by its binary length `Nat.log2 n + 1`. The paper gives
  no number in unary.
- **Canonical order of sets: sorted codes.** Sets of facts are listed by sorting their bit-string
  codes, rather than ordering the facts themselves. This gives a computable canonical form
  without defining a new order on `Fact`.
- **No length prefixes or separators beyond framing.** Framing alone makes every component
  self-delimiting. The last component of a pair (the candidate D′, and the argument list inside a
  fact) is not framed, as in `encPair`.

## Size bounds (proved in `Spec.lean`)

Write `|·|` for the length of a bit string and `binLen n = log₂ n + 1`. Then:

- `|encNat n| ≤ binLen n ≤ |encNat n| + 1` (`length_encNat_le_binLen`, `binLen_le_length_encNat`).
- For a fact: `2·|encFact f| + 1 ≤ 9·factSize f` and `factSize f ≤ 2·|encFact f| + 1`.
- For a set of facts: `|encFactSet s| = Σ_{f ∈ s} (2·|encFact f| + 1)`, which lies between
  `Σ_{f ∈ s} factSize f` and `9 · Σ_{f ∈ s} factSize f`.
- For an instance: `|enc i| = 2·|enc D| + 1 + 2·|enc t̄| + 1 + |enc D′|`. This gives
  - `Spec.enc_length_le`: `|enc i| ≤ 18 · (size i + 1)` (c = 18, d = 1);
  - `Spec.size_le_enc`: `size i ≤ 1 · (|enc i| + 1)` (c = 1, d = 1).

The encoding length and `Problem.size` are therefore linearly related. In particular,
`log₂ |enc i|` and `log₂ (size i)` differ by at most an additive constant, so the logarithmic
space bound is the same whichever measure is used.

## Imports

Besides `Problem`, `Spec.lean` imports:

- `CslibFrontier.Computability.Complexity.Classes.LogSpace`, for `NL` and `LogSpaceHard`;
- the encoding modules `…Encodings.Nat.Bits`, `…Encodings.List` and `…Encodings.Pair`, for
  `encNat`, `encList`, `encBits` and `encPair`.
