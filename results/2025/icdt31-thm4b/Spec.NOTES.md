# Notes on `Spec.lean`

Statement, with the DescriptiveComplexity library, of Theorem 4 (second claim) of
Artale, Gnatenko, Ryzhikov and Zakharyaschev for linear queries in data complexity:
for every linear datalog^○◇ query `q = (π, G)` (`Problem.Param`) the answering
problem is in NL, and for some linear query it is NL-hard.

```lean
def MainStatement : Prop :=
  (∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NL) ∧
  (∃ q, DescriptiveComplexity.NL.Hard (Spec.wellFormed q ⊓ Spec.problem q))
```

`MainStatement` is neither proved nor assumed. Everything else is proved without
`sorry` and without new axioms. `scripts/check.sh` prints `CHECK PASSED`.

## Declarations

| Lean | Role |
|---|---|
| `Spec.edbList q` | the symbols of `EDB(π)`, computed from the rules, without repetition (`mem_edbList`: membership is `Problem.IsEDB`) |
| `Spec.Rel q`, `Spec.L q` | the relational vocabulary (instance `(L q).IsRelational`) |
| `Spec.Presents q A I` | “the structure `A` presents the concrete instance `I`” |
| `Spec.problem q` | the decision problem on `L q`-structures |
| `Spec.wfSentence q`, `Spec.wellFormed q` | the first-order well-formedness sentence and its decision problem (`DecisionProblem.ofSentence`) |
| `Spec.encoding q`, `Spec.encoding_size q` | the encoding of `Problem.Instance`; its size is `Problem.size` (by `rfl`) |
| `Spec.faithful q` | `IsYes q I ↔ (wellFormed q ⊓ problem q) (encoding of I)` |
| `Spec.decoding q` | the computable decoding |

## The vocabulary `L q`

The universe of a structure has four sorts, each a unary relation:

* `pos`: **bit positions**, ordered by the binary relation `posLt`. The position
  of rank `i` (the number of positions below it) carries the binary digit of
  weight `2^i` of every number written on the positions.
* `obj`: **objects**. `objBit o p` holds when the name of the object `o` (a
  natural number) has digit `1` at the position `p`.
* `tm`: **time points**, one per slice of `D`, ordered by the binary relation
  `tmLt`. The time point of index `j` (the number of time points before it)
  stands for the slice `D_{l+j}`.
* `junk`: **junk elements**. They occur only in the encodings of syntactically
  invalid instances (see below).

Numbers written on the positions (unary relations):

* `startPos`, `startNeg`: the first timestamp is `l = a − b`, where `startPos`
  writes `a` and `startNeg` writes `b`;
* `nowPos`, `nowNeg`: the same for the query timestamp `ℓ`;
* `tupleBit i` for each `i < arity(G)`: the `i`-th entry of the tuple `d̄`.

For the `j`-th symbol `R` of `EDB(π)`, of arity `m`, the vocabulary has an
`(m+1)`-ary relation `atom j`. `atom j (t, o₁, …, oₘ)` says that the atom
`R(name(o₁), …, name(oₘ))` is in the slice of the time point `t`. A symbol is a
pair (name, arity), so one EDB symbol has one arity, and an atom represented in
a structure always has as many arguments as its symbol's arity.

## The problem on structures

`Spec.Presents q A I` reads an instance off a structure:

* `I.db.start = a − b` and `I.time = c − d`, where `a, b, c, d` are the numbers
  written by `startPos`, `startNeg`, `nowPos`, `nowNeg`;
* `I.db.slices` has one slice per time point. The slice of index `j` contains
  exactly the ground atoms `R(v₁, …, vₘ)` for which some time point `t` of index `j`
  and elements `o₁, …, oₘ` satisfy `atom R (t, o₁, …, oₘ)`, where `vᵢ` is the name
  of `oᵢ` (the number written by the row `objBit oᵢ ·`);
* `I.tuple` has length `arity(G)`, and its `i`-th entry is the number written by
  `tupleBit i`.

A “number written by `X`” (`Spec.BitVal`) is the `v` whose digit `2^i` is `1` exactly
when some position of rank `i` satisfies `X`. Ranks and indices are counts of
elements below (`Nat.card`), so `Presents` is a statement about the structure
alone, and isomorphism-invariance (`Presents.map`) is proved by transport. A
structure presents at most one instance (`Presents.unique`).

`Spec.problem q` holds on `A` when `A` has no junk element and some (hence the)
instance `I` presented by `A` satisfies `Problem.IsYes q I`. The answer is
therefore the textbook semantics (`Problem.Entails`, together with the other
conditions of `IsYes`) on the instance the structure stands for. Two conditions
of `IsYes` are checked by the problem and are not built into the vocabulary:
at least two slices, and `ℓ ∈ tem(D)`. Also checked: the tuple entries must be
names of objects occurring in `D`.

## Well-formedness

`Spec.wfSentence q` is the conjunction of:

1. every element has exactly one of the sorts `pos`, `obj`, `tm`, `junk`;
2. `posLt` is a strict linear order on the positions and relates only positions;
3. `tmLt` is a strict linear order on the time points and relates only time points;
4. `objBit` relates objects to positions; `startPos`, `startNeg`, `nowPos`,
   `nowNeg` and every `tupleBit i` hold only of positions;
5. for each `j`, `atom j (t, o₁, …, oₘ)` implies that `t` is a time point and
   each `oᵢ` is an object;
6. distinct objects have distinct names.

Each clause has a realization lemma (`realize_sortsClause`, …,
`realize_wfSentence`). On well-formed structures the ranks of positions are
`0, …, w−1` and the reading above is ordinary binary notation. Time points are
indexed `0, …, n−1` in their order. Distinct objects are distinct values of `D`.

The decoder does not need the sentence: every finite structure presents an
instance. The sentence is there so that `wellFormed q ⊓ problem q` talks only
about structures that look like encodings. Junk elements are a sort of their
own and are allowed by the sentence. A structure with junk is well-formed and
is a no-instance of `problem q`.

## The encoding

Universe of the encoding of an instance `I` (`Spec.Univ q I`):

```
Fin (width I) ⊕ {d // d ∈ objSet I} ⊕ Fin (number of slices) ⊕ Fin (junkCount q I)
```

* **Positions.** `width I` is the largest `Nat.size` of a number of the instance:
  `l⁺ = max(l,0)`, `l⁻ = max(−l,0)`, `ℓ⁺`, `ℓ⁻`, the tuple entries, and the names of
  the objects. Position `i` gets rank `i`, so every number is written exactly.
* **Objects.** These are the elements of `objSet I`, which is exactly the active
  domain `Δ_D` (`mem_objSet`: membership is `TemporalDB.InDomain`). Each object
  is named by itself.
* **Time points.** One per slice, in order. Time point `j` stands for `D_{l+j}`.
* **Relations.** `encRel q I`, a computable `Bool`-valued function.
  `atom j (t, o₁, …, oₘ)` is decided by membership of the atom in the `Finset`
  of slice `t`.

### Unary vs. binary numbers

* **The length of `tem(D)` is in unary**, as the set of time points. `Problem.size`
  counts one unit per slice, so this is allowed by the size bounds. The slices are
  the elements of the timeline; the query timestamp is not a marked time point.
* **`l`, `ℓ`, the object names and the tuple entries are in binary.**
  `Problem.size` counts these numbers by their binary length. A unary encoding
  would make the universe exponential in the size and break `card_le`. Capping is
  not answer-preserving here:
  * replacing an object name by its minimum with a bound can merge two objects;
  * replacing `l` or `ℓ` alone by such a minimum shifts `ℓ` relative to `tem(D)`.

  So no number is capped. Dropping these numbers altogether, and keeping only the
  abstract database, would break `le_card`: an instance whose size is dominated by
  long names or timestamps would encode on a much smaller universe. Writing them
  in binary keeps the encoding exact, so the decoder recovers the instance itself,
  with its names and timestamps, and not just an isomorphic copy.
* **Signed integers** `l`, `ℓ` are written as `a − b` with `a = z.toNat` and
  `b = (−z).toNat` (two natural numbers), which avoids a separate sign relation.
* **Tuple entries** are numbers written on positions, not marks on object
  elements. An entry may be a value that is not in `Δ_D`. Such an instance is a
  no-instance and still has to be encoded faithfully. Writing the entries as
  numbers also makes every structure present an instance; there is no “exactly
  one marked element” to check.

### Syntactically invalid instances (junk)

The relations of `L q` represent only atoms over symbols of `EDB(π)` with the
right number of arguments, and tuples of length `arity(G)`. `Spec.Valid q I`
(decidable) says that every atom of `D` satisfies these conditions and the tuple
has length `arity(G)`. These are exactly the conditions of `IsYes` that the
vocabulary cannot express. `IsYes` implies validity (`valid_of_isYes`).

* A valid instance has no junk element.
* An invalid instance gets `Problem.size I` junk elements. Since `size I ≥ 2`,
  there is always at least one, so its encoding is a no-instance of `problem q`,
  as it should be.

The number `size I` is chosen so that `le_card` holds for invalid instances too:
their atoms can have unbounded arity and arbitrary names, which the rest of the
universe does not account for.

### Size bounds

Proved as `card_le_size` and `size_le_card`. Write `N` for the cardinality of the
universe.

* `N ≤ 4 · (size I + 1)`, since each of the following is at most `size I`:
  * `width I`, because every number's binary length is counted by `size`;
  * `|Δ_D|`, because each object occurs in some atom and costs at least one unit;
  * the number of slices;
  * `junkCount`.
* `size I ≤ c · (N + 1)^(M+2)`, where:
  * `M` is the sum of the arities of the `EDB(π)` symbols;
  * `c = 6 + arity(G) + (|EDB(π)| + 1) · (C + M)`;
  * `C` is the sum of the encoding lengths of the names and arities of the
    `EDB(π)` symbols.

  For a valid instance the bound has four parts:
  * each timestamp costs at most `width + 2`;
  * each tuple entry costs at most `width + 1`;
  * each atom costs at most `C + M · (width + 1)`;
  * a slice has at most `(|EDB(π)| + 1) · (|Δ_D| + 1)^M` atoms (an injection into
    `Option (Fin |EDB(π)|) × (Fin M → Option Δ_D)`, `slice_card_le`).

  For an invalid instance, `size I = junkCount ≤ N`.

The constants depend on `q` only, as `Encoding` requires for each fixed `q`.

## The decoding

`Spec.dec` is a computable function on `FinPresentation (L q)`:

* if some element is junk, it returns the fixed no-instance `Spec.noInstance`
  (empty database, so not over `EDB(π)`);
* otherwise it returns `Spec.dInst S`, which computes the reading of `Presents`
  directly:
  * ranks and indices by counting;
  * numbers as sums of powers of two (`dVal`): the number written by `X` is
    `∑ 2^i` over the `i ∈ {0, …, card}` such that some position of rank `i`
    satisfies `X` (`dHasBit`). Every rank is at most the cardinality of the
    structure (`dRank_le`), so no digit is missed. The sum runs over distinct
    `i`, so its binary digits are exactly the marked ranks
    (`testBit_sum_two_pow`), and this holds on every structure, well-formed
    or not;
  * slice `j` as the image of the true tuples of the `atom` relations at time
    points of index `j`.

`d_presents` shows that the decoded instance is the one the structure presents,
so soundness follows from `Presents.unique`. The decoder returns `some` on every
structure, so totality holds whether or not the structure is well-formed.

The decoder is computable and is not run in the file (there is no `#eval`).

## Changes from the previous statement

The previous statement (`previous/`) was rejected by the lint of the decoder.
The lint flagged only `Spec.orBits`. That function OR-ed together the powers
`2 ^ i` for the ranks `i` in a list. Two things were flagged:

* the exponent was an element of a list, which the linter does not recognize
  as a count;
* the result of the recursive call was used under `|||`.

The only change is in the decoder:

* `orBits` is removed.
* `dVal` now sums `2 ^ i` over
  `i ∈ (Finset.range (card + 1)).filter (dHasBit S X)`. The exponent `i` ranges
  over a range bounded by the cardinality of the structure, so it is a count.
  There is no recursion, so neither `Coding.Budget.fix` nor a `Spec.Bound`
  certificate is needed.
* `d_bitVal` is reproved with the Mathlib lemma
  `Finset.toFinset_bitIndices_sum_two_pow`. It still says that the decoded
  number is the one that `Presents` reads.

The following are unchanged:

* the vocabulary `L q`;
* the problem `problem q`;
* the well-formedness sentence `wfSentence q`;
* the encoding, with its size bounds and faithfulness proof;
* the definition of `Presents`.

`scripts/check.sh` prints `CHECK PASSED`, and the lint flags nothing on either
side.

## Other choices

* **One problem for all structures.** `problem q` is defined on every
  `L q`-structure, including non-well-formed ones; there the reading by counting
  is still defined, and the restriction to well-formed structures is made by
  `wellFormed q ⊓ problem q`, as `MainStatement` requires.
* **Order relations rather than successor relations** for positions and time
  points. A strict linear order is first-order definable, so the well-formedness
  sentence can require it. Saying that a successor relation forms a single chain
  is not first-order.
* **The answer is the concrete semantics.** `problem q` reads the instance and
  evaluates `Problem.IsYes` on it. The datalog^○◇ semantics is not restated on
  structures, so the problem has exactly the semantics fixed in `Problem.lean`.
* **Iso-invariance** is proved by transporting `Presents` along isomorphisms. The
  problem does not depend on the encoder: `Presents` only mentions the relations of
  the structure.
