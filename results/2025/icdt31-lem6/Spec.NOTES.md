# Notes on `Spec.lean`

The statement is Lemma 6, second sentence: for every 2-counter machine `M` that does not halt
(`q : Problem.Param`), the answering problem for the query `(π_M, G)` is NL-hard in data
complexity. `MainStatement` says that `wellFormed q ⊓ problem q` is `NL.Hard`, for every `q`.
NL-hardness in the library means hardness under relativized ordered first-order reductions.

## Vocabulary (`Spec.Rel`, `Spec.lang`, `Spec.L q`)

The vocabulary does not depend on the machine: `L q := lang` for every `q`. It has four sorts,
given by unary predicates, and these relations:

| symbol | arity | meaning in an encoded instance |
|---|---|---|
| `time` | 1 | a time point; there is one per slice `D_l, …, D_r` |
| `obj` | 1 | an object; there is one per distinct object name |
| `occ` | 1 | an atom occurrence; there is one per entry of a slice list |
| `pos` | 1 | a bit position |
| `kind R` (`R ∈ {T, U₁, U₂}`) | 1 | the occurrence is an atom of relation `R` |
| `qobj` | 1 | the queried object `d` |
| `startBit`, `timeBit` | 1 | the bits of `|l|` and `|ℓ|`, where `ℓ` is the queried timestamp |
| `tle` | 2 | the reflexive linear order on time points, in slice order |
| `ple` | 2 | the reflexive linear order on bit positions, least significant bit first |
| `at` | 2 | `at f t`: occurrence `f` belongs to the slice of time point `t` |
| `arg1`, `arg2` | 2 | the first and second arguments (objects) of an occurrence |
| `nameBit` | 2 | `nameBit a p`: bit `p` of the name of object `a` is 1 |
| `startNeg`, `timeNeg` | 0 | `l < 0` and `ℓ < 0` |

The orders are reflexive, following the library's binary-number layer (`bitRank`, `binNum`,
`BinEnum`).

## The problem on structures (`Spec.problem`, `Spec.SHolds`)

Read over a structure `A`:

* `nTime`: the number of time points.
* `tRank t`: the number of time points strictly below `t` for `tle` (this is `bitRank`).
* `startV`, `timeV`: the integers given by the sign relation and the bits. The absolute value is
  `binNum ple pos bit = ∑ 2^(rank of the position)`.
* `SFact ℓ R a b`, i.e., "`R(a, b) ∈ D_ℓ`": some element `f` with `occ f` and `kind R f` has
  `at f t` for a time point `t` with `startV + tRank t = ℓ`, and has `arg1 f a` and `arg2 f b`.
* `SHolds`: `2 ≤ nTime`, `startV ≤ timeV < startV + nTime`, and some `qobj` element `o` lies in
  the domain and satisfies `GEntails (piM M) SFact timeV G o`.

`GHolds`, `GDom`, `GIsModel` and `GEntails` restate `Body.Holds`, `InDomain`, `IsModel` and
`Entails` from `Problem.lean`. The only change is that objects range over any type and the EDB
atoms are given by a predicate. `holds_iff`, `inDomain_iff` and `entails_iff` prove that, for
`F = factsOf D`, the restated versions are exactly the definitions of `Problem.lean`. So
`problem` evaluates the same program `π_M`, with the same semantics, over the temporal database
the structure carries. The three input conditions of `Problem.IsYes` (`l < r`, `ℓ ∈ tem(D)`,
`d ∈ Δ_D`) are part of `SHolds`, as they are part of `IsYes`.

Conventions for structures that are not well-formed (they do not matter on well-formed ones):

* several `qobj` elements are read as a disjunction;
* `tRank` and `binNum` are read off the relations even when `tle` or `ple` is not an order;
* occurrences with several kinds, time points or arguments give one atom per combination.

`problem` is isomorphism-invariant (`sHolds_iso`). The proof transports all relations,
`nTime`, `tRank` and `binNum` along the isomorphism, then uses the transfer lemma
`FactMap.entails_iff`.

## The encoding (`Spec.encoding`)

For an instance `D`, the universe `Univ D` is

    Fin (#slices) ⊕ Fin (#distinct object names) ⊕ Fin (#atom occurrences) ⊕ Fin (width D)

* **Time points**: one per element of `D.slices`. They are ordered by index, so the time point
  of index `k` stands for timestamp `l + k`. Empty slices still get a time point.
* **Atom occurrences** (`occs D`): one per entry of each slice list, in list order, repetitions
  included, paired with the slice index. Duplicates are kept on purpose. `Problem.size` counts
  every list entry, so collapsing duplicates into a set would break the no-compression bound
  `le_card`: a slice could repeat one atom arbitrarily often while the universe stayed the same.
* **Objects** (`objs D`): the deduplicated list of the queried object `d` and the arguments of
  all occurrences. The queried object is always an element, even when it is not in `Δ_D`. In
  that case it is in no atom, and the instance is a no-instance on both sides.
* **Bit positions**: `width D` of them, where `width D = natBits (bigNum D)`, the bit length of
  the largest number of the instance (`|l|`, `|ℓ|` and all object names). Every number of the
  instance fits in this width.

### Why the numbers are in binary

The instance contains the integers `l` and `ℓ` and the object names, all natural numbers, and
`Problem.size` counts all of them in binary. No unary encoding, capped or not, works for them:

* An uncapped unary encoding of any of them can be exponentially larger than the instance,
  which breaks `card_le`.
* Object names are identities, not quantities. Capping them would merge distinct objects and
  change the answer.
* Capping `l` or `ℓ` on its own changes the answer. The answer depends on whether `ℓ − l` lies
  in `[0, #slices)` and on its value, so capping one of them changes the difference. For
  example, with `l = 10⁹` and `ℓ = 10⁹ + 1`, a cap below `10⁹` maps both to the same value.
* Leaving the bits out entirely does not work either. An instance with one atom `T(2^K, 2^K)`
  has size `Θ(K)` but only a constant number of slices, objects and occurrences, which breaks
  `le_card`.

So every number is written in binary over the shared, linearly ordered positions, as the
library does for its binary-number problems (`Numbers/Binary.lean`, `Numbers/BinRel.lean`).
Signs are nullary relations. The number of slices is represented in unary, as the time-point
sort. The position of `ℓ` relative to `l` is not stored. The problem computes it from the two
binary values, as `Problem.IsYes` does from `start` and `time`.

### Relations (`Spec.relBool`)

All relations are `Bool`-valued computations on the indices: `decide` on index comparisons,
`Nat.testBit` for bits, `decide (z < 0)` for signs. The encoder is a plain `def`.

### Size bounds

`encoding_size` is `rfl`: the size is exactly `Problem.size`.

* `card_le` uses `card ≤ 5 · (size + 1)`, because each of `#slices`, `#occurrences` and
  `width` is at most `size`, and `#objects ≤ 1 + 2·#occurrences`.
* `le_card` uses `size ≤ 5 · (card + 1)²`. Each number has at most `width` bits, so
  `size ≤ 3 + 3·width + #slices + #occurrences · (1 + 2·width)`.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence q` is one first-order sentence (`wfLang`): the conjunction of the clauses below.
`realize_wfLang` gives its meaning `Spec.WF`, field by field.

1. `wfSorts`: every element has exactly one of the four sorts.
2. `wfTyped1`, `wfTyped2`: every relation is typed. Kinds apply to occurrences, `qobj` to
   objects, `startBit` and `timeBit` to positions. `tle ⊆ time²`, `ple ⊆ pos²`,
   `at ⊆ occ × time`, `arg1, arg2 ⊆ occ × obj`, `nameBit ⊆ obj × pos`.
3. `wfOrder time tle` and `wfOrder pos ple`: each is a reflexive linear order on its sort
   (reflexive on the sort, transitive, antisymmetric, total on the sort).
4. `wfFun at`, `wfFun arg1`, `wfFun arg2`: every occurrence has exactly one time point, one
   first argument and one second argument.
5. `wfKind`: every occurrence has exactly one kind among `T`, `U₁`, `U₂`.
6. `wfNames`: distinct objects have distinct names (they differ at some position).
7. `wfQuery`: exactly one object is queried.
8. `wfUsed`: every object is the queried object or an argument of some occurrence, because the
   object sort of an encoding holds exactly those names.
9. `wfSign`: a negative sign comes with a nonzero absolute value, so `−0` is excluded.

These clauses describe the structures that represent instances. Conditions that only concern the
answer are not in well-formedness: at least two slices, the queried timestamp in `tem(D)`, the
queried object in `Δ_D`. They belong to `Problem.IsYes` and to `SHolds`, and an instance that
violates them is a no-instance, not junk. Leading zero positions are allowed: a structure with
more positions than needed still denotes the same numbers.

## Faithfulness (`Spec.faithful`)

`faithful` is proved in full. It has two parts:

* **Encodings are well-formed** (`enc_wf`). Each clause is checked on `Univ D`. Name
  distinctness uses `objs` being duplicate-free and `Nat.eq_of_testBit_eq`, since all names are
  below `2^width`.
* **The semantics agree** (`enc_sHolds`):
  * `nTime = #slices`;
  * `startV = l` and `timeV = ℓ`, via `BinEnum.binNum_eq_of_testBit`;
  * the rank of time point `k` is `k`, via `BinEnum.bitRank_eq`;
  * the map sending object `o` to its name `(objs D)[o]` is a bijection between the atoms of
    the structure and the atoms of `D` (`enc_factMap`), so `Δ_D` and entailment correspond
    (`FactMap.dom_iff`, `FactMap.entails_iff`).

## Decoding (`Spec.decoding`)

`decode : FinPresentation lang → Option Instance` is a plain computation. It returns `none`
unless exactly one element is marked `qobj`. Otherwise it returns the instance with:

* `start` and `time`: the sign times `∑ 2^rank` over the marked positions, where the rank of a
  position counts the positions strictly below it (`valC`);
* `slices`: for each `i < #time points`, the list of atoms `R(a, b)`, one for each choice of an
  occurrence `f` of kind `R` at a time point of rank `i` with `arg1 f a` and `arg2 f b`
  (`sliceC`);
* `obj`: the queried element.

Objects are named by their index in `Fin card`, not by the binary names in the structure. The
answer does not depend on object names, and index names make the decoder sound on every
presented structure with one queried object, without checking the names. On an encoded
instance, the decoder returns the original instance up to a renaming of objects and the order
of atoms within a slice.

`decode_sound` uses the same transfer lemma, with `Fin.val` as the object map.
`decode_total` uses only the `wfQuery` clause of well-formedness.

## Other choices

* The transfer lemma (`FactMap`) needs injectivity only on a set `S` of elements that contains
  the domain: the objects for the encoding, everything for isomorphisms and the decoder.
* The statement is exactly the required `MainStatement`. It is neither proved nor assumed
  anywhere.
