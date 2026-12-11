# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.3, first sentence, of Bienvenu, Figueira, Lafourcade, *Shapley
Revisited* (PODS 2025): `eval-#ms_ACQ`, with the query as part of the input and without
constants, is #P-hard under polynomial-time 1-Turing reductions. The concrete problem is the
one of `Problem.lean` (`Problem.Instance`, `Problem.size`, `Problem.count`). The statement is

```lean
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
```

where `OneCallHard` is the library's hardness under one-call reductions: one first-order
(ordered, relativized) interpretation followed by a post-processing term. `MainStatement` is
neither proved nor assumed. Everything else is proved, with no `sorry` and no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Role |
|---|---|
| `Spec.L` (`Language.acqms`) | vocabulary of encoded instances |
| `Spec.problem` | the count on structures (`msCount`) |
| `Spec.WF`, `Spec.wfSentence`, `Spec.wellFormed` | well-formedness: a Lean predicate, the same condition as a first-order sentence (`realize_wfSentence : A ⊨ wfSentence ↔ WF A`), and `DecisionProblem.ofSentence wfSentence` |
| `Spec.Elem`, `Spec.encRel`, `Spec.encoding` | the encoder: universe, relations (as `Bool` computations), size bounds |
| `Spec.encoding_size` | `encoding.size = Problem.size` (by `rfl`) |
| `Spec.faithful` | `Problem.count I = (problem.restrict wfSentence) (encoding of I)` for every `I` |
| `Spec.decode`, `Spec.decoding` | the computable decoder and its `CountDecoding` bundle |

## Vocabulary

Nine relation symbols:

* six unary *sorts*: `rel` (relation names), `pos` (positions), `var` (variables), `cst`
  (constants), `atom` (query atoms), `fact` (database facts);
* `hasPos(r, p)`: `p` is one of the positions of relation name `r`; the arity of `r` is the
  number of its positions;
* `relOf(e, r)`: the atom or fact `e` is over relation name `r`;
* `arg(e, p, t)`: the term of the atom or fact `e` at position `p` is `t` (a variable for an
  atom, a constant for a fact).

Tuples of arbitrary length are thus represented with a fixed vocabulary: each atom or fact is
an element, and its tuple is the ternary relation `arg` over the positions of its relation
name.

## The encoding of an instance `I = (σ, q, D)`

The universe `Elem I` is the disjoint union of:

| Sort | Elements | Number |
|---|---|---|
| `rel` | the relation names `0, …, k-1`, `k = σ.length` | `k` |
| `pos` | the positions `0, …, size I - 1` | `size I` |
| `var` | the variables occurring in `q` (`Problem.queryVars`) | ≤ `size I` |
| `cst` | the constants occurring in `D` (`Problem.dbConsts`) | ≤ `size I` |
| `atom` | the distinct atoms of `q` (`Problem.atoms q = q.toFinset`) | ≤ `size I` |
| `fact` | the facts of `D` | ≤ `size I` |

Relations (`encRel`, through `hasPosB`, `relOfB`, `argB`):

* `hasPos(r, p)` iff `p < σ[r]`;
* `relOf(α, r)` iff the relation name of the atom/fact `α` is `r`; an atom or fact whose
  relation name is not in the schema (`≥ k`) is over no relation element;
* `arg(α, p, x)` iff the tuple of the atom `α` has the variable `x` at index `p`;
  `arg(φ, p, c)` likewise for a fact `φ` and a constant `c`.

### Choices made, and why

* **Arities in unary, capped at `size I`.** The arity `σ[r]` is written in unary, as the
  size of the set of positions marked by `hasPos(r, ·)`. The position line has `size I`
  elements, so the marked set is `{p < min(σ[r], size I)}`. In effect the encoder writes
  `min(σ[r], size I)` in unary. The cap is needed because an arity may be exponential in its
  binary length, and the bound `card_le` forbids writing it in unary uncapped. The cap does
  not change the answer:
  every atom and every fact `R(t)` has `t.length + 2 ≤ atomSize ≤ size I`
  (`length_lt_size_query`, `length_lt_size_db`). So `t.length = σ[R]` iff
  `t.length = min(σ[R], size I)`. Positivity of arities is also preserved, since
  `size I ≥ 1` when the schema is nonempty. The only use the problem makes of arities is
  these two well-formedness checks.
* **The position line has exactly `size I` elements.** `size I` is the cap, so it is also
  the length of the line on which the capped arities are written. The same line keeps the
  universe at least `size I`, which gives the no-compression bound `le_card`. Without it,
  the bound would fail: `size` counts the binary length of variable names, constants and
  relation names, while the encoding keeps only their identity. For example, one variable
  named `2^1000` contributes about 1000 to `size` but one element to the universe. The
  universe size is between `size I` and `6 · size I` (`card_elem_le`, `size_le_card_elem`).
* **Names are identities, not numbers.** Variables, constants and relation names are
  encoded as elements: two distinct names give two distinct elements, and the numeric value
  is not represented. The count depends only on which names are equal (this is what
  `Corr.count_eq` establishes, for an arbitrary injective naming). For variables and
  constants, a unary encoding is impossible anyway: a name can be exponential in `size I`,
  and capping would merge distinct names and change the answer. Variables and constants are
  separate sorts, even when they carry the same number, as in `Problem` (a query has only
  variables, a database only constants).
* **The query as a set of atoms.** There is one atom element per *distinct* atom of `q`. The
  order and the repetitions of the list `q` are not represented. `Problem.count` depends on
  `q` only through its set of atoms: `Satisfies` quantifies over membership in `q`,
  `IsAcyclic` is about `atoms q = q.toFinset`, and `WellFormed` quantifies over membership.
  Repetitions add to `size I`, but the position line already keeps the universe at least
  `size I`.
* **Positions are not ordered in the structure.** The semantics on structures never needs
  the order of positions: an atom is sent to a fact when, position by position, the images
  of its terms are the fact's terms. The decoder orders the positions of each relation name
  by element index, consistently for all atoms and facts over that name. The count does not
  depend on this choice.
* **Ill-formed instances are encoded by the same rules.** No special case is made for an
  instance that is not `Problem.WellFormed`. Its encoding is the same construction, and it
  fails `wfSentence`: an arity `0` leaves a relation element with no position, a relation
  name outside the schema leaves an atom or fact with no relation, and a tuple of the wrong
  length has a set of argument positions that differs from the positions of its relation
  name. Both directions are proved: `enc_wf` (well-formed instance ⇒ `WF`) and
  `wellFormed_of_wf` (`WF` ⇒ well-formed instance). So on ill-formed instances the
  restricted problem returns `0`, which is `Problem.count`.

## The problem on structures (`Spec.problem`, `msCount`)

`msCount` mirrors `Problem.count` element by element:

* `Maps h a f`: `a` and `f` are over the same relation names, and `arg(f, p, h x)` whenever
  `arg(a, p, x)`. This is the structural form of `(R, t.map h) = f`.
* `Supports T` (for a set `T` of elements): some `h : A → A` sends every atom to a member of
  `T` (`Problem.Satisfies`).
* `IsMinSupport T`: `Supports T` and no proper subset of `T` supports
  (`Problem.IsMinimalSupport`).
* `Acyclic A`: there is a `SimpleGraph` on the atom elements that `IsTree`, such that
  `vars(α) ∩ vars(α') ⊆ vars(β)` whenever `β` is on a path (`Walk.IsPath`) from `α` to `α'`.
  Here `vars(α)` is the set of terms of `α` (`Problem.IsAcyclic`).
* `msCount A`: if `Acyclic A`, the number of sets `T` of fact elements with
  `IsMinSupport T`; `0` otherwise.

The definition is isomorphism-invariant (`msCount_of_equiv`). It is not restricted to
well-formed structures by itself: `problem.restrict wfSentence` does that, returning `0`
off `wfSentence`, as `Problem.count` returns `0` off `WellFormed`. The empty query: with no
atom element there is no tree (Mathlib trees are nonempty), so the count is `0`. This is
the convention of `Problem.count`.

## Well-formedness (`WF`, `wfSentence`)

`wfSentence` is a conjunction of 18 first-order sentences, and `realize_wfSentence` proves
it equivalent to the Lean predicate `WF`:

1. every element has exactly one sort (one sentence for coverage, five for disjointness);
2. typing: `hasPos ⊆ rel × pos`; `relOf ⊆ (atom ∪ fact) × rel`;
   `arg ⊆ (atom × pos × var) ∪ (fact × pos × cst)`;
3. every relation name has at least one position (positive arity);
4. every atom and every fact is over at least one relation name, and over at most one;
5. if `e` is over `r`, then `e` has a term at every position of `r`, and at no other position
   (every `arg(e, p, t)` has `p` a position of the relation name of `e`); the term at a
   position is unique;
6. no two distinct atoms, and no two distinct facts, have the same relation name and the
   same terms (sets of atoms and of facts, as in `Problem`);
7. every variable occurs in an atom, and every constant occurs in a fact.

The decoder relies on conditions 3–6 and on the typing of `relOf`. The other conditions (the
sorts, the rest of the typing, and condition 7) exclude junk elements, so that every element
of a well-formed structure plays exactly one role in the instance it decodes to.

Some things are allowed:

* unused positions, because the encoding has `size I` of them;
* relation names that no atom or fact uses, because the schema may contain such relations;
* arbitrary nonempty sets of positions for relation names. The encoding uses nested initial
  segments of the position line, but the semantics never compares the positions of two
  different relation names.

So well-formed structures are not all isomorphic to encodings: the number of positions and
the shape of the position sets can differ. Every one of them still decodes to an instance
with the same count.

## The decoder (`Spec.decode`)

On a presentation `S` (universe `Fin n`), `decode` first decides `WF (Fin n)`, which is
decidable because the universe is finite and the relations are `Bool` computations. If
`WF` fails, it returns `none`. Otherwise it returns `decodeInst S`:

* the relation names are the `rel` elements in increasing order. The `i`-th one is relation
  name `i`, and its arity is the number of its positions;
* an atom or fact element `e` becomes `(i, [t₀, …, t_{m-1}])`. Here `i` is the index of its
  relation name, and `t_j` is the index (as an element of `Fin n`) of its term at the `j`-th
  position of that relation name, positions taken in increasing order. Variables and
  constants are therefore named by their element index;
* the query is the list of decoded atoms (one per atom element), and the database is the
  finite set of decoded facts.

`decode` is a plain `def`, compiled by `scripts/CheckSpec.lean`, and so is the encoder
`encRel`. `decoding.total` holds because a well-formed presentation passes the `WF` test.
`decoding.sound` holds because the decoded instance is `Problem.WellFormed`
(`decode_wellFormed`) and in correspondence with the structure (`decCorr`), so its count is
`msCount` of the structure.

The encoder and the decoder were also run with `#eval` (outside the project files) on a
small example: `R(x, y) ∧ R(y, z)` over `{R(a, b), R(b, c), R(a, a)}`, which has two minimal
supports. A hand-written presentation of this instance satisfies `WF` and decodes to an
instance whose `Problem.count` is `2`. A junk presentation decodes to `none`.

## Faithfulness

`Corr I A` packages a correspondence between a concrete instance and a structure:

* bijections between atom elements and `atoms q`, and between fact elements and `D`;
* for each atom (fact) element, the list of its terms in the order of the concrete tuple,
  named by an injective naming of variables (constants);
* `Maps` and the variables of atoms read off these lists.

`Corr.count_eq` proves that, on a `WellFormed` instance, `Problem.count I = msCount A`. Both
the encoding (`encCorr`) and the decoding (`decCorr`) provide such a correspondence.
`faithful` then splits on `Problem.WellFormed I`. In one case the encoded structure satisfies
`wfSentence` and `encCorr` applies. In the other it does not, and both counts are `0`.
