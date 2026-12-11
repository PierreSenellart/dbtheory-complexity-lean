# Notes on `Spec.lean`

`Spec.lean` states Proposition 5.7, second sentence, of ten Cate, Kolaitis, Lutz,
*Query Repairs*, for the problem of `Problem.lean`. On input `q₁, q₂, n`, the problem
tests `edit-dist(q₁, q₂) ≤ n`. The promise is that both queries are cores. The claim is
that the problem is NP-complete under this promise. `MainStatement` is stated, not
proved. Everything else is proved, with no `sorry` and no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.

## Vocabulary (`FirstOrder.Language.cqPair`, `Spec.L`)

| Symbol | Arity | Meaning |
|---|---|---|
| `isPos p` | 1 | `p` is a position |
| `lt p q` | 2 | position `p` comes before position `q` |
| `isVar x` | 1 | `x` is a variable |
| `isRel r` | 1 | `r` is a relation symbol |
| `inQ1 a`, `inQ2 a` | 1 | `a` is an atom of the body of `q₁` (resp. `q₂`) |
| `relOf a r` | 2 | the relation symbol of atom `a` is `r` |
| `arg a p x` | 3 | the argument of atom `a` at position `p` is variable `x` |
| `head1 p x`, `head2 p x` | 2 | the answer variable of `q₁` (resp. `q₂`) at position `p` is `x` |
| `bound p` | 1 | `p` is in the marked set whose size carries the bound `n` |

## The encoding (`Spec.encoding`)

The universe of the structure that encodes `i` is `Spec.Elt i`, an inductive type with
these elements:

* `pos j` for `j < Problem.size i`: the positions. `lt` is the order of their indices.
* `var v` for each number `v` that occurs as a variable anywhere in `i` (in either
  head, or in an argument of any atom of either body): one element per distinct
  variable. A number used in both queries gives a single element.
* `rel r` for each number `r` that occurs as a relation symbol: one element per
  distinct symbol, shared by both queries.
* `atom1 k` for `k < q₁.body.length`, and `atom2 k` for `k < q₂.body.length`: one
  element per entry of each body list.

The encoder `Spec.encRel` sets the relations as follows:

* `arg (atomₖ) (pos j) (var v)` holds iff entry `j` of that atom's argument list is `v`.
* `head1 (pos j) (var v)` holds iff entry `j` of `q₁.head` is `v`, and likewise for
  `head2`.
* `relOf (atomₖ) (rel r)` holds iff that atom's relation symbol is `r`.
* `bound (pos j)` holds iff `j < min n (cap i)`, where `Spec.cap i` is
  `q₁.body.length + q₂.body.length`.

The encoder and the decoder are plain computable `def`s. `#guard` tests at the end of
`Spec.lean` run both of them on small inputs.

### Choices made in the encoding

1. **Variables and relation symbols are elements; their numeric names are not
   written.** Only equality between names matters: `Problem.IsYes` and
   `Problem.Promise` do not change when variables are renamed by a permutation of ℕ and
   relation symbols by another one. This is proved in Lean (`Spec.isYes_rn_iff`,
   `Spec.promise_rn_iff`).
2. **Lists use one shared, strictly ordered set of positions.** An argument list, or a
   list of answer variables, puts its `j`-th entry at the position of rank `j`. Its
   length is the number of positions it uses, and the used positions are closed
   downwards. Order and repetitions in these lists matter in `Problem.lean` (the head
   is compared position by position, and `Nodup` is part of well-formedness). So they
   are encoded exactly.
3. **The number of positions is `Problem.size i`.** This is enough for every argument
   list, every head, and the marked set: all of these have length at most `size i`
   (`Spec.size_ge`). It also keeps the universe from being smaller than the declared
   size. That size counts the binary lengths of all names and of `n`, and choice 1
   does not otherwise represent them. The library's fixed size is
   `encoding.size = Problem.size`, which holds by `rfl`. The bounds are
   `size ≤ card(universe) ≤ 5 · size`: the variables, relation symbols and atoms
   each number at most `size`.
4. **Body atoms are elements, one per list entry.** Repeated entries give distinct
   elements with the same content. An atom present in both bodies gives one element
   of each kind. The structure is read as a *set* of atoms per body. That is all
   `Problem.IsYes` and `Problem.Promise` use: membership in the body list, and the
   canonical instance `body.toFinset`.
5. **The bound `n` is written in unary, after capping.** The marked set `bound` has
   `min(n, cap i)` elements: the positions of index below that number. Writing `n`
   itself in unary would break the size bounds, since `n` is in binary in
   `Problem.size`. The cap does not change the answer. `edit-dist(q₁, q₂)` is at most
   the number of distinct body atoms, so it is at most `cap i` (`Spec.editDist_le`;
   this also covers an empty candidate set, where `sInf` is `0`). So
   `edit-dist ≤ n ↔ edit-dist ≤ min(n, cap i)`, which is used in
   `Spec.isYes_iff_of_rn`. The cap is the total length of the body lists, which can be
   computed directly from the input.
6. **`Problem.WellFormed` is not part of `wellFormed`.** Its conditions are equal head
   lengths, repetition-free heads, safety, and one arity per relation symbol. They are
   part of `Problem.IsYes`, so they live in `Spec.problem`. `promise_faithful`
   requires `Problem.Promise i ↔ (wellFormed ⊓ promise)(encode i)` for *every*
   instance, including those that violate `Problem.WellFormed`, because the promise
   only says both queries are cores. So every encoded structure has to satisfy
   `wellFormed` (`Spec.wellFormed_elt`).

## Semantics on structures

`Spec.ReadsWith ν i` says that the structure represents the instance `i` when its
variables and relation symbols are named by `ν : A → ℕ`. It holds when all of the
following hold:

* `ν` is injective on variables and on relation symbols.
* For each query, `head1`/`head2` reads as the head list (`Spec.ListReads`): `head p x`
  holds exactly when `p` is a position, `x` is a variable, and the entry of the list
  at the rank of `p` is `ν x`. Also, every entry of the list comes from such a pair.
  The rank of a position (`Spec.rank`) is the number of positions before it.
* For each query, every element marked `inQ1` (resp. `inQ2`) reads as an atom of the
  body, and every atom of the body is read from such an element (`Spec.BodyReads`). An
  element reads as atom `α` (`Spec.AtomReads`) when it has a `relOf` element, its
  `relOf` elements are exactly the relation symbol named `α.rel`, and `arg a` reads as
  `α.args`.
* `min(|bound|, cap i) = min(n, cap i)`.

`Spec.Reads A i` is `∃ ν, ReadsWith ν i`. Elements and facts that play no role in it
are ignored. Examples are unused variables, `bound` marks outside the positions, and
`relOf` or `arg` facts on elements that are not atoms.

* `Spec.problem A := ∃ i, Reads A i ∧ Problem.IsYes i`.
* `Spec.promise A := ∃ i, Reads A i ∧ Problem.Promise i`.

Both are isomorphism-invariant: `Reads` transports along isomorphisms
(`Spec.Reads.transport`). On a finite structure, two readings differ by a renaming of
variables and relation symbols. Their heads agree, their bodies agree as sets, and
`min(n, cap)` agrees. So they agree on `IsYes` and on `Promise` (`Spec.Reads.iff`).
Every encoded structure reads as its own instance (`Spec.reads_elt`), and the
structure a decoder input presents reads as the decoder's output
(`Spec.reads_of_mem_dec`). `faithful`, `decoding.sound`, `promise_faithful` and
`promise_sound` follow from these facts.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a conjunction of first-order sentences. `Spec.realize_wfSentence`
proves it equivalent to the Lean predicate `Spec.Clean`. The conjuncts are:

* `lt` relates only positions, and is irreflexive, transitive and total on positions
  (a strict linear order).
* For `head1`, `head2`, and `arg a` for every element `a`:
  * the relation relates positions to variables;
  * it relates each position to at most one variable;
  * the positions it uses are closed downwards under `lt`.
* Every element marked `inQ1` or `inQ2` has exactly one `relOf` element, and that
  element is a relation symbol.

On purpose, it does not require the sorts to be disjoint, `bound` to lie inside the
positions, or anything about the bodies beyond the above. None of that affects
`Reads` or the decoder.

## Decoding (`Spec.decoding`, decoder `Spec.dec`)

On a presented structure `S`, the decoder returns `none` unless `S` satisfies
`Clean`. This is a decidable check, so `dec` returns a value on every well-formed
nonempty presentation (`total`). Otherwise it returns `Spec.build S`:

* Variables and relation symbols are named by their indices in `Fin S.card`.
* Each list is read position by position, in order of rank.
* The relation symbol of an atom is the index of its unique `relOf` element.
* Each body lists the atom elements in index order.
* `n` is the number of `bound` elements.

The decoded instance need not equal the encoded one, even on an encoding: names,
body order and repetitions, and `n` beyond the cap can all differ. It agrees with it
up to these, and that is what `Reads.iff` uses.

## Other modeling points

* The arity of the queries is not fixed (as in `Problem.lean`, point 8 of its notes).
* `wfSentence` and `wellFormed` are `noncomputable`: the library's `fo%` sentences
  are built with `Formula.iAlls`. The encoder (`encoding.relBool` = `Spec.encRel`)
  and the decoder (`decoding.dec` = `Spec.dec`) do not depend on them, and both are
  compiled.
* `MainStatement` is the required text, preceded by `open DescriptiveComplexity` so
  that `DecisionProblem` and the membership notation resolve.
