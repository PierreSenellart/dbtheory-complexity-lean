# Notes on Spec.lean

Target: Theorem 3.6, item 3 of Calautti, Livshits, Pieris, Schneider, "Below and Above
Why-Provenance for Datalog Queries" (PODS 2024): `WhyMultiplicity_NR[LDat]` is NP-complete in
data complexity. The fixed part of the input is the linear Datalog query
`q : Problem.Param`. The measured part is `i : Problem.Instance` (database, tuple, bag).

## The statement

```lean
open Cslib.Complexity in
def MainStatement : Prop :=
  (∀ q, {i | Problem.IsYes q i} ∈ NP Spec.enc) ∧
  (∃ q, NPHard Spec.enc {i | Problem.IsYes q i})
```

- `NP` is `Cslib.Complexity.NP` (`CslibFrontier/Computability/Complexity/Classes/NP.lean`).
  It uses polynomial-time verifiers on multitape Turing machines, with instances encoded by
  `Spec.enc` and certificates of length given by a polynomial in `(enc i).length`.
- `NPHard` is the set-valued `Cslib.Complexity.NPHard`
  (`CslibFrontier/Computability/Complexity/Reduction.lean`), which is `PolyTimeHard @NP`: every
  NP problem, whatever the encoding of its instances, has a polynomial-time many-one reduction
  to the target problem under `Spec.enc`. The promise-problem `NPHard` in
  `Classes/Promise/Reduction.lean` is not imported.
- Membership is required for every linear Datalog query and hardness for some query, as the
  task prescribes. This matches "data complexity" in the paper: the query is fixed, and only
  the database, tuple and bag are encoded and measured.

## The encoding `Spec.enc : Problem.Instance ↪ List Bool`

It is built only from library encodings (`Turing.MultiTapeTM`):

| Component | Encoding |
|---|---|
| natural number `n` (predicate name, constant, multiplicity) | `encNat`: binary digits `Nat.bits n`, least significant first; `0` is the empty word; length `Nat.size n` |
| fact `R(c₁,…,cₘ)` | `Spec.encFact`: `encPair encNat (encList encNat)` on `(R, [c₁,…,cₘ])` |
| bag pair `(α, k)` | `Spec.encEntry := encPair encFact encNat` (`k` in binary, as the paper requires) |
| tuple `t̄` | `encList encNat` |
| finite set `s` (database `D`, bag) | `Spec.encFinset e`: `encList e` of the elements of `s`, sorted |
| instance `(D, t̄, bag)` | `encPair (encFinset encFact) (encPair (encList encNat) (encFinset encEntry))` on `(D, (t̄, bag))` |

Library conventions: `frame w` is self-delimiting with length `2·|w| + 1`;
`encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`; `encList e [a₁,…,aₙ]` is
`frame (e a₁) ++ … ++ frame (e aₙ)`.

### Choices

1. **Field order.** The instance is encoded as the right-nested triple `(db, (tuple, bag))`,
   in the declaration order of `Problem.Instance`. This is the layout `enc_structure` would
   produce. It is written out by hand because `encFinset` is a new encoding.
2. **Canonical order for finite sets.** A `Finset` has no order of its own, so the encoder
   needs a canonical list. Elements are sorted by `Spec.keyLE e`, the lexicographic order
   (Mathlib's `LinearOrder (List Bool)`) of their encodings under `e`. Since `e` is
   injective, this is a total order. `Finset.sort` (merge sort) makes it computable. The
   word therefore depends only on the set and not on how it was built. Injectivity of
   `encFinset e` follows from injectivity of `encList e` and from `Finset.sort_eq`.
3. **Binary numbers.** Predicate names, constants and multiplicities are all in binary
   (`encNat`). This matches `Problem.numSize` and the paper's requirement that `k` is given
   in binary.
4. **No validation in the encoding.** Every value of `Problem.Instance` has an encoding,
   including ill-formed inputs (wrong arities, bag facts not in `D`, zero or conflicting
   multiplicities). By `Problem.IsYes` (via `WellFormedInput`), such inputs are no-instances.
   Words that do not decode to an instance lie outside the range of `enc`, so they are not
   instances of the problem.
5. **Computability.** `enc` is an ordinary computable definition. `scripts/CheckSpec.lean`
   compiles a definition that uses it.

## Size bounds (proved in Spec.lean, with no `sorry` and only the standard axioms)

Write `|n|` for `Nat.size n`, so `|n| ≤ numSize n ≤ |n| + 1`. Then:

- `(encFact f).length = 2|R| + 1 + Σᵢ (2|cᵢ| + 1)`, so
  `(encFact f).length ≤ 3 · factSize f` and `factSize f ≤ (encFact f).length + 1`.
- `(enc i).length = 2·Σ_{f∈D}(2|encFact f|+1) + 1 + 2·Σ_{c∈t̄}(2|c|+1) + 1 +
  Σ_{(α,k)∈bag}(2|encEntry (α,k)|+1)` (`Spec.length_enc`).
- `Spec.enc_length_le`: `(enc i).length ≤ 20 · (size i + 1)` (constants `c = 20`, `d = 1`).
- `Spec.size_le_enc`: `size i ≤ (enc i).length + 1` (constants `c = 1`, `d = 1`).

So the encoding length and `Problem.size` are linearly related.
