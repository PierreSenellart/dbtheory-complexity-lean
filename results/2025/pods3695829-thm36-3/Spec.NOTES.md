# Notes on Spec.lean

Target: Theorem 3.6, item 3 of Calautti, Livshits, Pieris, Schneider, "Below and Above
Why-Provenance for Datalog Queries" (PODS 2024): `WhyMultiplicity_NR[LDat]` is NP-complete
in data complexity. The fixed part `q : Problem.Param` is the linear Datalog query
`Q = (Σ, R)`. The measured part `Problem.Instance` is `(D, t̄, (D', μ))`.

`MainStatement` says that `wellFormed q ⊓ problem q` is in NP for every `q`, and NP-hard
for some `q`. It is stated, not proved.

## Changes from the previous statement

The previous statement (in `previous/`) was rejected by the lint of the encoder
(`previous/REPORT.md`). It had two flags:

1. *iteration bound* in `relBool`: `List.ofFn` over `Fin (q.ar p)`. Here `p` is the
   predicate carried by the relation symbol `fact p` or `mult p`. The lint does not
   treat `q.ar p` as a count, because `p` is a natural number bound by the pattern match,
   not a variable ranging over a finite fixed type.
2. *recursion* in `tuplesF`, which the encoder reached through the cap on multiplicities
   (`capOf` → `leafBound` → `baseF` → `tuplesF`). The result of the recursive call is used
   under `Finset.image`.

The fixes change only the encoder. **The vocabulary `L q` (and `Rel q`), the problem
`problem q`, the sentence `wfSentence q`, `wellFormed q`, and the decoder are unchanged.**

1. `relBool` no longer builds the tuple `p(name x̄)` with `List.ofFn`. It compares
   candidate facts with the tuple `x̄` by `argsMatch l g`. This checks that the list `l` has
   length `n` and that its `j`-th entry is `g j`, for every `j` in `List.range l.length`,
   so the iteration is bounded by the length of a list of the instance.
   `argsMatch_iff : argsMatch l g = true ↔ l = List.ofFn g` makes it exactly the previous
   test.
   - `fact p (x̄)` is now `(factMatches i p (name ∘ x̄)).Nonempty`: some fact of `D` has
     predicate `p` and arguments matching `name x̄`. `factMatches_nonempty_iff` says that this
     holds iff `p(name x̄) ∈ D`, as before.
   - `mult p (u, x̄)` now uses `capKx q i p (name ∘ x̄)`, the same supremum over the bag as
     `capK`, with the test `e.1 = p(name x̄)` replaced by `e.1.pred = p ∧ argsMatch …`.
     `capKx_eq` says `capKx q i p g = capK q i ⟨p, List.ofFn g⟩`, so the relation is the
     same as before.
2. The cap on multiplicities no longer uses the cardinality of the enumerated set
   `baseF q D`. It uses a closed-form upper bound of that cardinality:
   `leafBound q i = maxBody q · (|sch(Σ)| · (|dom(D)| + 1) ^ maxAr q) + 1`. This is a count
   to a fixed power. `leafBound` now takes the instance `i` (its database is `i.db`) rather
   than a `Finset Fact`, so that the lint reads `(|dom(D)| + 1) ^ maxAr q` as a count to a
   fixed power. With a `Finset Fact` argument, the lint read it as a "fixed base" and
   required the database to be fixed. `tuplesF` and `baseF` remain, but only in proofs
   (`card_baseF_le`, `count_le_leafBound`).

No `Coding.Budget.fix` recursion and no `Spec.Bound` certificate are needed. The lint
reports no flag on either side.

## Vocabulary `L q`

`L q` has no function symbols. Its relation symbols (`Spec.Rel q`, indexed by arity) are:

| symbol | arity | meaning |
|---|---|---|
| `fact p`, for `p ∈ edb(Σ)` | `ar p` | `fact p (c̄)`: `p(c̄)` is a fact of `D` |
| `mult p`, for `p ∈ edb(Σ)` | `ar p + 1` | `mult p (u, c̄)`: the element `u` is a *counter* of the fact `p(c̄)` |
| `tuple` | `ar R` | the answer tuple `t̄` |

- `edb(Σ)` is computed from the program (`edbF q`, with `mem_edbF : p ∈ edbF q ↔
  IsExtensional q.program p`). The vocabulary is therefore finite, and it depends on `q` only.
- Facts with intensional predicates, or with predicates outside `sch(Σ)`, cannot occur in a
  well-formed input (`WellFormedInput` requires `D` to be over `edb(Σ)`). They get no
  relation symbol.
- Predicate arities come from `q.ar`. Nullary predicates give nullary relations.
- The multiplicity of a fact is written in **unary**: `μ(p(c̄))` is the number of elements `u`
  with `mult p (u, c̄)`. The counter comes first in `mult p`.

## The problem on structures (`problem q`)

Generic facts and trees over an arbitrary type of constants are defined first:
`GFact C`, `GTree C`, `GLabelOccurs`, `GNonRec`, `GInBase`, `IsGPT`. They mirror
`Problem.Fact`, `PTree`, `LabelOccurs`, `NonRecursive`, `InBase` and `IsProofTree` clause
by clause, with the constants taken from `C` instead of `ℕ`. In particular, rule
assignments are `h : ℕ → C`.

On an `L q`-structure `A`:

- `DBOf q A α`: `α = p(x̄)` with `p ∈ edb(Σ)` and `fact p (x̄)`.
- `MultOf q A α u`: `α = p(x̄)` with `p ∈ edb(Σ)` and `mult p (u, x̄)`.
- `Holds q A` holds when some `x̄` with `tuple(x̄)` has a tree `T : GTree A` such that:
  - `T` is labeled `R(x̄)` at the root;
  - `T` is a proof tree w.r.t. `DBOf q A` (`IsGPT`) and is non-recursive (`GNonRec`);
  - for **every** fact `α` over `A`, the number of leaves labeled `α` equals
    `Nat.card {u // MultOf q A α u}`.

  The last condition is `bagsupport(T) = (D', μ)`. A fact with no counters must label no
  leaf.

Isomorphism invariance (`holds_of_equiv`) is proved by renaming trees along the
isomorphism. Leaf counts use classical decidable equality on `GFact A`, because `A` is an
arbitrary type.

## Well-formedness (`wfSentence q`, `wellFormed q`)

`wfSentence q` is the first-order sentence "the relation `tuple` contains exactly one
tuple" (`Formula.iExsUnique`; `wellFormed_iff` gives its meaning). This is the only
condition the decoder needs. Everything else is either built into the vocabulary or
handled by the semantics on every structure:

- the answer tuple must lie in `dom(D)`: the root of a proof tree is in `base(D, Σ)`;
- bag facts must belong to `D`: a fact with at least one counter must label a leaf;
- bag multiplicities must be positive and unique: unary counts are positive and unique by
  construction.

## Encoding (`encoding q`)

`size` is `Problem.size` (`encoding_size` holds by `rfl`).

**Universe.** `Univ q i = {c // c ∈ dom(D)} ⊕ Fin (poolSize q i)`:

- one element per constant of `dom(D)` (`domF`), named by the constant itself;
- `poolSize q i = Problem.size i + capMax q i` auxiliary elements. The counters of every bag
  fact are taken from them. The same auxiliary elements serve as counters for all facts:
  fact `α` uses the first `capK q i α` of them.

The `Problem.size i` auxiliary elements are there for the size bound `le_card`.
`Problem.size` counts constants and predicate names in binary. For example, one fact
`E(2^1000)` has size about 1000 but only one constant. Without these elements the universe
could be polynomially smaller than the declared size.

**Relations** (`relBool`, a computable `Bool`-valued function):

- `fact p (x̄)` iff the fact `p(name x̄)` is in `D`. Here `name` sends a constant element to
  its constant, and the `j`-th auxiliary element to `bigM i + j`, a number above every
  constant. `name` is injective. The test is computed as "some fact of `D` has predicate
  `p` and an argument list matching `name x̄` position by position" (`factMatches`,
  `argsMatch`).
- `mult p (u, x̄)` iff `u` is the `j`-th auxiliary element with `j < capK q i (p(name x̄))`.
  This is computed as `capKx q i p (name ∘ x̄)`, which equals that value (`capKx_eq`).
- `tuple (x̄)` iff the input satisfies the input restrictions (`wfB q i`, a decidable form
  `WFIb` of `Problem.WellFormedInput`, with `wfib_iff`) and `name x̄ = t̄`.

**Capping multiplicities.** A multiplicity `k` is in binary in `Problem.size`, so it cannot
be written in unary as it stands. The encoder writes `capOf q i k = min k
(leafBound q i + 1)` instead:

- `leafBound q i = maxBody q · (|sch(Σ)| · (|dom(D)| + 1) ^ maxAr q) + 1`;
- `maxBody q` is the maximal length of a rule body;
- `maxAr q` is the maximal arity of a predicate of `sch(Σ)`.

`|sch(Σ)| · (|dom(D)| + 1) ^ maxAr q` bounds the size of `baseF q D` (`card_baseF_le`).
`baseF q D` is a finite superset of `base(D, Σ)`: the facts over `sch(Σ)` with the right
arity and constants in `dom(D)`. `count_le_leafBound` (proved in Lean, using the linearity
of `q`) says that in every non-recursive proof tree w.r.t. `D`, every fact labels at most
`leafBound q i` leaves. So capping never changes the answer:

- in a yes-instance every multiplicity is at most `leafBound q i`, and is unchanged;
- a larger multiplicity becomes `leafBound q i + 1`, which no tree can match.

`leafBound q i ≤ maxBody q · |sch(Σ)| · (size + 1)^(maxAr q) + 1` (`card_domF_le`). This is
polynomial in the size of the instance for a fixed `q`. If a fact appears in the bag
several times, `capK` takes the largest capped value. This only happens in ill-formed
inputs.

**Ill-formed inputs.** If the input violates `WellFormedInput`, the encoder leaves the
relation `tuple` empty, so the encoded structure is not well-formed. Such an input is a
no-instance (`IsYes` includes `WellFormedInput`), and `faithful` holds on it. This
convention is needed: facts with non-extensional predicates or wrong arities have no
relation symbol, so they cannot be encoded faithfully otherwise.

**Size bounds.**

- `card_le`: `Nat.card (Univ q i) = |dom(D)| + size + capMax`, with `|dom(D)| ≤ size` and
  `capMax ≤ leafBound + 1`. This gives a bound of `(maxBody·|sch(Σ)| + 4)·(size + 1)^(maxAr + 1)`.
- `le_card`: `size ≤ poolSize ≤ Nat.card (Univ q i)`.

## Faithfulness (`faithful q`)

`transfer` relates the two sides. Take a nonempty structure `A` and an injective naming
`g : A → ℕ`, under which the database of `A` corresponds exactly to `D`. Suppose also that
the counters of `A` match the bag up to a cap that cannot affect any leaf count. Then trees
over `A` and concrete trees correspond: `T ↦ toP (T.map g)` in one direction, and preimages
(`IsGPT.exists_preimage`) in the other. The correspondence preserves:

- the proof-tree property;
- non-recursiveness;
- the root;
- leaf multiplicities.

`faithful_of_wf` applies it to the encoding (`g = name`). The ill-formed case is handled
directly.

## Decoding (`decoding q`)

`decode q S` is computable:

- It returns `none` on the empty structure, and when `tuple` does not have exactly one
  tuple.
- Otherwise it reads off an instance, naming the element `x : Fin S.card` by the number
  `x.val`:
  - `D` is the set of facts `p(x̄)` with `fact p (x̄)`, for `p ∈ edb(Σ)`;
  - `t̄` is the unique tuple of `tuple`;
  - the bag holds each fact with at least one counter, its multiplicity being its number of
    counters.

`decode_sound` applies `transfer` (`g = Fin.val`, no cap) and derives the input
restrictions of the decoded instance from the existence of a proof tree. For example, the
answer tuple lies in `dom(D)` because the root is in `base(D, Σ)`. `decode_total` follows
from the well-formedness sentence.

## Other choices

- Generic trees over `ℕ` are converted to and from `Problem.PTree` by `ofP` and `toP`, and
  the correspondences between the two versions of each notion are proved exactly
  (`isProofTree_iff_ofP`, `nonRec_iff_ofP`, `leaves_ofP`, …).
- Sanity checks of the encoder in this version (`#eval`, not in the files). The query is
  `R(x) :- E(x)` and the instance is `({E(5)}, (5), {(E(5), 2)})`:
  - the universe has the constant `5` and 18 auxiliary elements;
  - `fact E` holds only at `5`, and `tuple` holds only at `5`;
  - exactly two elements are counters of `E(5)`.

  With the multiplicity `10^6` instead, `E(5)` gets `leafBound + 1 = 6` counters.
- The decoder is unchanged from the previous statement, and these checks did not run it
  again.
