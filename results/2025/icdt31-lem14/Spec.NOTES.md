# Notes on `Spec.lean`

Result: Lemma 14 of Artale, Gnatenko, Ryzhikov, Zakharyaschev, *Deciding the Data Complexity
of LTL Monadic Datalog Queries* (“If a query is vertically unbounded, then it is L-hard”).
For every value `q : Problem.Param`, a connected, vertically unbounded datalog^○_lm query
`(π, G)`, `MainStatement` states that the answering problem on well-formed structures,
`Spec.wellFormed q ⊓ Spec.problem q`, is `LOGSPACE`-hard under the library's first-order
reductions. `MainStatement` is stated and not proved. Everything else (encoding, size bounds,
faithfulness, decoding) is proved with no `sorry` and only the standard axioms.

## Vocabulary `Spec.L q`

The vocabulary depends on the fixed query, which is allowed because the query is the fixed
part of the problem.

| symbol | arity | meaning in an encoded instance |
|---|---|---|
| `time` | 1 | the element is a time point of `tem(D)` (one per slice) |
| `obj` | 1 | the element is an object of `Δ_D` |
| `before` | 2 | strict order of the time points (`D_l` first) |
| `now` | 1 | the time point of the timestamp `ℓ` |
| `ans` | 1 | the object `d` |
| `bad` | 1 | flag: some atom of `D` is not over the EDB schema of `π` (set on every element) |
| `fact R m h` | `m + 1` | `fact R m h (x, y₁, …, yₘ)`: `R(y₁, …, yₘ) ∈ D_t`, where `t` is the time point `x` |

There is one `fact` symbol for each EDB relation `R` of `π` and each arity `m` with which `R`
is used in `π` (`EDBArity q R m := IsEDB R ∧ HasArity R m`). Since `π` is well formed, that
arity is unique. The proof `h` is part of the symbol, so the symbols are exactly the EDB
relations of `π` with their arities. Relation names are therefore not written as numbers: each
EDB relation has its own symbol.

## Encoding `Spec.encoding q`

For an instance `I = (l, [D_l, …, D_r], ℓ, d)`, the universe is

    Univ I = Fin (#slices) ⊕ (Obj I ⊕ Fin (size I))

where `Obj I` is the set of numbers that occur as arguments of the atoms of `I`.

* **Timeline: unary.** There is one `time` element per slice. Element `i` stands for the
  moment `l + i`, and `before i j ↔ i < j`.
* **Timestamp `ℓ`: unary, relative to `l`.** If `l ≤ ℓ < l + #slices`, the time point
  `i = ℓ − l` is marked `now`. Its value can be read off as the size of a marked set: it is
  the number of time points `before` it (`timeIdx`). If `ℓ ∉ tem(D)`, no element is marked
  `now`.
* **The offset `l` is not represented.** Moving `D` and `ℓ` together in time does not change
  the semantics of `Problem.IsYes`, because rules are checked at every `t ∈ ℤ`. Only the
  relative position `ℓ − l` matters, and it is encoded in unary as above. No capping is
  needed: `ℓ − l` is in range exactly when it is below the number of slices, which the size
  counts in unary. The decoder takes `l = 0`.
* **Objects: anonymous elements.** Each distinct number occurring in an atom gets one `obj`
  element, and its numeric value is not represented. Certain answers do not change under an
  injective renaming of objects. The object `d` is marked `ans` when it occurs in an atom.
  Otherwise no element is marked, since then `d ∉ Δ_D` and the instance is a no-instance.
* **Atoms.** `fact R m _ (i, y₁, …, yₘ)` holds when the first argument is the time point `i`,
  the others are objects, and the atom `(R, [y₁, …, yₘ])` belongs to the list `D_{l+i}`.
  Repeated atoms in a slice are represented once (set semantics, which is also how
  `Instance.facts` reads them).
* **Atoms outside the schema.** An atom whose relation is not an EDB relation of `π`, or is
  one but with another arity, makes `IsYes` false. No `fact` symbol can represent it.
  Instead, the encoder computes the Boolean `badb` ("some atom is outside the schema") and
  sets `bad` on *every* element when it holds. Objects that occur only in such atoms still
  get an `obj` element.
* **Padding.** There are `size I` padding elements, which satisfy no unary symbol. They are
  needed for the no-compression bound `le_card`. `Problem.size` counts binary lengths
  (of `l`, `ℓ`, `d`, relation names and object names) and every repeated atom, and none of
  these has a counterpart of the same size in the structure. For example, a huge `l` gives a
  huge size with a fixed structure. With padding of exactly `size I` elements, both bounds are
  linear:
  `Nat.card (Univ I) = #slices + #objects + size I ≤ 3 · (size I + 1)`, using
  `#slices ≤ size I` and `#objects ≤ #argument occurrences ≤ size I`; and
  `size I ≤ Nat.card (Univ I)`.
* **Computability.** The encoder `relBool` is a plain `def`. It uses list membership on `ℕ`,
  comparisons on `Fin`, and Boolean versions of the schema tests (`isIDBb`, `hasArityb`,
  `edbArityb`, proved equivalent to `Program.IsIDB`, `Program.HasArity` and `EDBArity`).
  Problem.lean defines its predicates with `open Classical`, so its own decidability
  instances are not used.

`encoding_size` holds by `rfl`: the declared size is `Problem.size`.

## The problem `Spec.problem q` (`Spec.Holds`)

The problem is defined on all structures:

* the database read off a structure `A` (`Facts q A`) has objects that are elements of `A`.
  `R(ds) ∈ D_t` when there is a `time` element `x` with `timeIdx x = t`, all elements of `ds`
  are `obj` elements, and `fact R m _ (x, ds)` holds. Here `timeIdx x` is the number of
  `time` elements `before` `x` (a `Nat.card`). Atoms whose first argument is not a time point
  or whose other arguments are not objects are ignored;
* yes-instances: no element is `bad`; there are two distinct `time` elements (this is
  `l < r`); and there are elements `ℓ` (`now`, `time`) and `d` (`ans`, `obj`) with
  `d ∈ Δ` of that database and `CertainAnswer π (Facts q A) G (timeIdx ℓ) d`. The
  certain-answer semantics is `Problem.CertainAnswer` itself, instantiated with the elements
  of `A` as objects (Problem.lean's semantics is polymorphic in the object type).

Isomorphism invariance is proved by transporting `Facts` and `timeIdx` along the isomorphism.

## Well-formedness `Spec.wfSentence q`

A conjunction of first-order sentences (`WF` is the same conditions as a `Prop`;
`realize_wfSentence` proves they agree):

1. no element is both `time` and `obj`;
2. `before` relates only time points;
3. `before` is irreflexive,
4. transitive,
5. and total on time points. So it is a strict linear order of the time points. A linear
   order is used rather than a successor relation because a successor relation cannot be
   checked to be a single path in first-order logic;
6. a `now` element is a time point, and 7. there is at most one;
8. an `ans` element is an object, and 9. there is at most one;
10. for every EDB symbol `fact R m _` (a finite conjunction over the list `edbSyms π`), the
    first argument is a time point and the others are objects.

Every encoded instance satisfies these conditions (`wf_enc`), including no-instances: an
out-of-range `ℓ` (no `now`), `d ∉ Δ_D` (no `ans`), atoms outside the schema (`bad`), and a
single slice. The following are deliberately *not* required, because encodings of legitimate
instances violate them or because they are irrelevant to the decoding:

* that a `now` or `ans` element exists (its absence encodes a no-instance);
* that every `obj` element occurs in some `fact` atom (objects of atoms outside the schema
  occur in none);
* anything about `bad` (it is a flag), or about the number of padding elements.

## Decoding `Spec.decoding q`

`decode q S` on a presented structure on `Fin S.card`:

* it returns `none` unless the Boolean checks `wfb` hold: `before` is irreflexive, at most
  one element is `now ∧ time`, and at most one is `ans ∧ obj`. These follow from the
  well-formedness sentence (`wfb_of_WF`), so every well-formed structure decodes (`total`);
* if some element is `bad`, it returns the fixed no-instance `⟨0, [], 0, 0⟩` (no slice);
* otherwise it returns `decInst`:
  * `l = 0`;
  * slice `k`, for `k < #time elements`, lists the atoms `R(y₁, …, yₘ)` with
    `fact R m _ (x, y₁, …, yₘ)` for the `time` elements `x` of index `k` and `obj` elements
    `yⱼ`. Objects are numbered by their position in `Fin S.card`. The decoder enumerates
    the EDB symbols (`edbSyms`) and all `m`-tuples of elements. The tuples are listed
    without recursion: the numbers `k < S.card ^ m` (`List.finRange`) are mapped by
    `finFunctionFinEquiv.symm` to the tuple of the `m` digits of `k` in base `S.card`. The
    arity `m` is fixed by the query, so `S.card ^ m` is polynomial in the size of the
    structure. `mem_tuples` shows that every tuple is listed;
  * `ℓ` is the index of the `now ∧ time` element, or `−1` (outside `tem(D)`) if there is none;
  * `d` is the number of the `ans ∧ obj` element, or `S.card` (not an object) if there is
    none.

`sound` says that the decoded instance is a yes-instance exactly when the presented structure
satisfies `problem q`. The decoder is a plain computable `def`, with no recursion of its own
(no `Coding.Budget.fix` and no `Spec.Bound` certificate are needed).

## Faithfulness

`faithful q : (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q)` is proved in full.
Every encoded instance is well-formed, and `Holds q (Univ I) ↔ IsYes q I`. The latter uses two
transports of certain answers along an injective renaming of objects and a time shift
(`certainAnswer_transport`): from `ℕ` to the objects of `I`, then from those objects to the
`obj` elements of the universe, shifted by `l`.

## Changes from the previous statement (`previous/`)

The linter of the encoder and the decoder flagged one place in the previous statement: the
recursion of `Spec.allTuples`, whose recursive result was used under a function
(`(allTuples c m).map (Fin.cons a)`). This is the only change:

* `allTuples` is removed. In `atomsAt`, the `m`-tuples over `Fin S.card` are now enumerated
  directly as `(List.finRange (S.card ^ m)).map finFunctionFinEquiv.symm` (base-`S.card`
  digits of the numbers below `S.card ^ m`). The enumeration is written inside `atomsAt`,
  where the base `S.card` is the size of the structure and the exponent `m` is the arity of an
  EDB symbol of the fixed query.
* `mem_allTuples` is replaced by `mem_tuples`, and the proof of `mem_atomsAt` is adjusted.

The vocabulary, the problem on structures, the well-formedness sentence, the encoding, and the
decoded instances are the same as in the previous statement: the list of atoms of each
slice is the same up to the order of the tuples.
