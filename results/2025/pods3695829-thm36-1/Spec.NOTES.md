# Notes on `Spec.lean`

Statement of Theorem 3.6 (1) of Calautti, Livshits, Pieris, Schneider, *Below and Above
Why-Provenance for Datalog Queries* (PODS 2024): for each C ∈ {Dat, LDat},
WhyMultiplicity_ALL[C] is NP-complete in data complexity. The concrete problems are those of
`Problem.lean`: one problem `Problem.IsYes q` per fixed part `q = (C, Q)`, `Q = (Σ, R)`, on
instances `(D, t̄, bag)`.

`MainStatement` claims, as required, membership in NP of `wellFormed q ⊓ problem q` for every
`q`, and NP-hardness for some `q` in each case `C`. It is stated, not proved.

## Declarations

| Declaration | Role |
|---|---|
| `Spec.Sym q`, `Spec.L q` | the relation symbols and the vocabulary (relational, `IsRelational` instance) |
| `Spec.mult` | the multiplicity of a bag entry, read in binary from the bit positions |
| `Spec.Reads q A ν J` | the structure `A`, with its elements named by `ν : A → ℕ`, is the concrete instance `J` |
| `Spec.Holds`, `Spec.problem q` | the problem on structures |
| `Spec.wfSentence q`, `Spec.WF q`, `Spec.wellFormed q` | the well-formedness sentence, its meaning as a `Prop` (`realize_wfSentence`), the decision problem |
| `Spec.encoding q`, `Spec.encoding_size q` | the encoding, with `size = Problem.size` |
| `Spec.faithful q` | `IsYes q I ↔ (wellFormed q ⊓ problem q) (encoding of I)` |
| `Spec.decoding q` | the computable decoding |
| `MainStatement` | the result |

## The vocabulary `L q`

The vocabulary depends on the fixed query `Q = (Σ, R)` (data complexity: the query is part of
the fixed part, so its schema may be part of the vocabulary). It has finitely many symbols:

- four unary sorts: `cst` (constants), `entry` (bag entries), `posn` (bit positions),
  `foreign` (pieces of the input outside the schema of `Q`, see below);
- `le` (binary), the order of the bit positions, and `bit e p` (binary), "the multiplicity of
  the entry `e` has bit 1 at position `p`";
- `ans`, of arity `ar(R)`: the tuple `t̄`;
- for every `P ∈ edb(Σ)`: `db P`, of arity `ar(P)`, the facts of `D` over `P`; and `bag P`, of
  arity `ar(P) + 1`, relating a bag entry (first argument) to the arguments of its fact.

The symbols `db P` and `bag P` carry a proof that `P ∈ edb(Σ)`; there are as many of them as
predicates in `edb(Σ)`.

## The encoding

For an instance `I = (D, t̄, bag)` the universe `Spec.Univ q I` is the disjoint union of

1. **one element per constant** of `I` (the constants of the facts of `D`, of `t̄`, and of the
   facts of the bag), sort `cst`. Constants are abstract values: an element stands for a
   constant, and the encoding does not write the number that names it. This is the usual
   representation of a database as a structure. Predicate names are not written either: a fact
   over `P ∈ edb(Σ)` is a tuple of `db P`.
2. **one element per entry of the bag list** (with repetitions, as listed). An entry `(α, k)`
   whose fact `α` is over a predicate `P ∈ edb(Σ)` with `ar(P)` arguments is of sort `entry`;
   the tuple `(e, c̄)` with `α = P(c̄)` is in `bag P`, and `k` is written in binary by `bit`. An
   entry whose fact is not of this form is of sort `foreign` and has no `bag` tuple or bit.
   Two entries of the list with the same fact and different multiplicities are two elements, so
   the condition that `µ` be a function stays a condition of the problem, as in `IsYes`.
3. **one element per fact of the list `D` that is not over a predicate of `edb(Σ)` with the
   arity of its predicate**, sort `foreign`. Such a fact has no tuple in the vocabulary; it is
   represented by an opaque element, which is enough since its presence makes the instance a
   no-instance (`IsYes` requires `D` to be a database over `edb(Σ)`).
4. **`size I` bit positions** `0, …, size I − 1`, sort `posn`, ordered by `le` as their
   indices.

The tuple `t̄` is the unique tuple of `ans` when it has length `ar(R)`; otherwise `ans` is
empty (such an instance is a no-instance, and so is the structure, see below).

The facts of `D` over `edb(Σ)` with the right arity are the tuples of the relations `db P`;
repetitions in the list `D` disappear, which matches `Problem`, where only membership in `D`
matters.

### Numbers

- **Multiplicities are written in binary.** The paper states that `k` is encoded in binary, and
  `Problem.size` counts its bit length. A unary encoding (a marked set of `k` elements) violates
  the no-padding bound `card_le`, since `k` can be exponential in `size I`. Capping `k` at a
  polynomial bound does change the answer, so it is not used: with the linear program
  `T(x) :– E(x), E(x)` and `T(x) :– T(x), E(x), E(x)`, query `(Σ, T)`, database `{E(a)}`,
  tuple `(a)`, the bag `{(E(a), k)}` is a yes-instance exactly when `k` is even and `k ≥ 2`. A
  bound `B` polynomial in the size is below `k` for `k` large enough (the size grows like
  `log k`), and of `k` and `k + 1` one has an answer different from that of `B = min(k, B)`. Each multiplicity
  satisfies `k < 2 ^ size I`, so the `size I` positions hold all its bits. The multiplicity is
  read back as `binNum le posn (bit e)` (the library's `DescriptiveComplexity.binNum`: the sum
  of `2 ^ rank p` over the positions `p` with `bit e p`, the rank being the number of positions
  below `p`).
- **Constants and predicate names** are not numbers of the problem but names. Constants are
  elements, predicates are relation symbols, as above.
- **The number of positions** is `size I` itself. This makes the no-compression bound
  `le_card` immediate (`size I ≤ card`).

### Size bounds

`encoding_size q : (encoding q).size = Problem.size` holds by `rfl`. The universe has
`|consts I| + |bag| + |untyped facts of D| + size I ≤ 4 · size I` elements (each constant
occurrence, bag entry and fact costs at least 1 in `Problem.size`), which gives `card_le` with
`c = 4`, `d = 1`; `le_card` holds with `c = 1`, `d = 1`.

### Computability

The relations are computed by `Spec.relBool` from the lists of the instance: decidable
membership tests on facts, `Nat.testBit` for the bits, and `decide (IsEdb q P ∧ …)` for the
sorts (instances of `Decidable` for `idb`, `sch` and `edb` are given at the top of the file).
The universe is a sum of `Fin` types and of the subtype of a `Finset ℕ`, with computable
`DecidableEq` and `Fintype`.

The relations `db P` and `bag P` compare the arguments of a fact with a tuple of elements using
`Spec.argsEq l x`. This test goes through the list `l` of constants of the fact (with
`List.zipIdx`): it checks that `l` has length `n` and that the `i`-th constant of `l` is the
constant of the element `x i`. It does not go through the indices `Fin P.arity` of the tuple,
because the arity `P.arity` of a predicate taken from a relation symbol is not a count for the
linter. `Spec.argsEq_iff` shows that `argsEq l x` is `l.map some = List.ofFn (cval ∘ x)`, which
is the condition used in the previous statement. The relation `ans` still uses
`List.ofFn (cval ∘ x)`: its arity `ar(R)` is part of the fixed part.

## The problem on structures

`Spec.problem q` holds of a structure `A` when

1. no element of `A` is `foreign`, and
2. there are an injective naming `ν : A → ℕ` and a concrete instance `J` such that
   `Reads q A ν J` and `Problem.IsYes q J`.

`Reads q A ν J` says that the facts of `J.db` are exactly the facts `P(ν(c̄))` for the tuples
`c̄` of `db P`; that `J.tuple = ν(c̄)` holds exactly for the tuples `c̄` of `ans`; and that the
pairs of `J.bag` are exactly the pairs `(P(ν(c̄)), mult e)` for the tuples `(e, c̄)` of
`bag P`. So `J` is the structure itself, with its elements named by numbers.

The semantics is thus the concrete one, `Problem.IsYes`, read on the structure: no second
version of proof trees or bagsupports is introduced. The answer does not depend on the naming:
`Spec.isYes_of_reads` shows that two injective readings of the same structure are equally
yes-instances, and `Spec.holds_iff_of_reads` that along any injective reading the problem is
"no foreign element, and the instance read is a yes-instance". Isomorphism invariance follows by
composing the naming with the isomorphism.

On structures, `ans` with no tuple is read as a tuple that is none of the `ν`-images, and `ans`
with two tuples cannot be read at all; both are no-instances.

## Well-formedness

`wfSentence q` is a first-order sentence (`realize_wfSentence` gives its meaning `WF q`):

- every element has exactly one of the sorts `cst`, `entry`, `posn`, `foreign`;
- `le` only relates positions, and is reflexive on positions, transitive, antisymmetric and
  total on positions (a linear order of the positions);
- `bit` relates entries to positions;
- the arguments of `ans` and of `db P` are constants; the first argument of `bag P` is an entry
  and the others are constants.

The finite conjunction over `P ∈ edb(Σ)` is `Formula.iInf` over the finite type
`{P // P ∈ edb(Σ)}`. The sentence holds on every encoded instance (`Spec.wf_enc`), including the
encodings of instances with untyped pieces. It does not require `ans` to have exactly one tuple,
nor each entry to have a fact: such structures are no-instances or represent bags with fewer
entries, and are still read as concrete instances.

`wfSentence` and `wellFormed` are `noncomputable` because Mathlib's `Formula.iInf` is; neither
is used by the encoder or the decoder.

## Faithfulness

`Spec.faithful q : (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q)` is proved in
full. The encoding of `I` has no foreign element exactly when every fact of `D` and every fact
of the bag is over `edb(Σ)` with the right arity, which every yes-instance satisfies. In that
case the encoding is read back as `I` itself, along the naming that sends a constant element to
its constant and the other elements to numbers above all the constants.

## The decoding

`Spec.decoding q` has `dec = Spec.decode q`, a computable function on presented structures
(`FinPresentation`):

- if some element is `foreign`, or `ans` holds of two different tuples, it returns a fixed
  no-instance (`noInst q`: empty database and bag, tuple of length `ar(R) + 1`);
- otherwise it returns `readInst S`, the instance read with each element named by its index:
  the facts `P(c̄)` for the tuples of `db P` (for `P` in the computed list `edbList q` of
  `edb(Σ)`), the tuple of `ans` (or a tuple of length `ar(R) + 1` if there is none), and the
  pairs `(P(c̄), multB e)` for the tuples `(e, c̄)` of `bag P`, where `multB` computes `mult`
  as a `Finset` sum.

The tuples of elements are listed by `Spec.tuples S n`, which maps the numbers below
`S.card ^ n` to the tuples of their base-`S.card` digits (`finFunctionFinEquiv.symm`). Every
`n` it receives is fixed: `ar(R)`, or `ar(P)` and `ar(P) + 1` for `P` in the list `edbList q`.
So `S.card ^ n` is a count raised to a fixed power. `Spec.mem_tuples` shows that every tuple is
in the list.

The decoder returns a value on every presented structure, so `total` holds without using
well-formedness, and `sound` holds on every presented structure.

## Checks

A small run of the encoder and of the decoder (the query `T(x) :– E(x)`, the instance
`D = {E(5), E(7)}`, `t̄ = (5)`, bag `{(E(5), 6)}`) gave the expected relations. The decoded
instance was `D = {E(0), E(1)}`, `t̄ = (0)`, bag `{(E(0), 6)}`: the same instance up to the
renaming of constants. This test is not part of the files.

## Changes from the previous statement

The previous statement was rejected by the lint of the encoder and of the decoder. It had two
flags. The vocabulary, the problem on structures (`Holds`, `Reads`, `mult`), the
well-formedness sentence, the universe of the encoding and the meaning of every relation are
unchanged. Only the two computations below changed.

- **Encoder** (`iteration bound: List.ofFn P.arity` in `Spec.relBool`). The cases `db P` and
  `bag P` used `List.ofFn (cval ∘ x)` over `Fin P.arity`. They now use `Spec.argsEq`, which goes
  through the list of constants of the fact (see *Computability*). The relations have the same
  value: the lemmas `enc_db` and `enc_bag'` keep their statements, through `argsEq_iff`.
- **Decoder** (`recursion: Spec.tuples`). `tuples` was a structural recursion whose result was
  used under `List.flatMap`. It is now a definition without recursion, `Spec.tuples S n` (see
  *The decoding*). Its first argument is the presented structure, not the number `S.card`, so
  that the power `S.card ^ n` has a count as base and a fixed exponent. Neither `Budget.fix` nor
  a size certificate (`Spec.Bound`) is needed.

