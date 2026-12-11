# Notes on `Spec.lean`

`Spec.lean` states the hardness part of Proposition 5.7 (Proposition 5.8 of the full version):
for every language `L` with a neutral letter such that `reduce(L)` is not local, `RES_set(L)` is
NP-hard. It uses the `DescriptiveComplexity` library: the problem `Problem.IsYes q` of
`Problem.lean` is encoded as a problem `Spec.problem q` on finite structures over a relational
vocabulary `Spec.L q`, restricted to the well-formed structures `Spec.wellFormed q`. The claim is

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

## Vocabulary (`Spec.L q`)

The vocabulary depends on the fixed part only through the alphabet size `q.n`. There are no
function symbols. Its relation symbols (`Spec.Rel q.n`) are:

| symbol | arity | meaning |
|---|---|---|
| `node` | 1 | the element is a node of the database |
| `fact` | 1 | the element is a fact (an edge `v -a-> v'`) of the database |
| `src` | 2 | `src f u`: the fact `f` starts at the node `u` |
| `tgt` | 2 | `tgt f v`: the fact `f` ends at the node `v` |
| `lab a`, one per letter `a : Fin q.n` | 1 | the fact is labeled by the letter `a` |
| `budget` | 1 | the element belongs to the marked set whose size is the threshold `k` |

Facts are elements of the universe, and not tuples of a ternary relation. This is because a
contingency set is a set of facts and has to be compared in size with the threshold. With facts
as elements, a set of facts is a set of elements and its size is the number of elements in it.
Since the alphabet is fixed, labels are unary predicates, one per letter, and not elements.

## The problem on structures (`Spec.problem q`, `Spec.Holds`)

A structure `A` is a yes-instance when:

1. `A` is finite;
2. every `fact` element carries some `lab a` mark. A fact with no letter label stands for a fact
   whose label is outside the alphabet, and makes the instance a no-instance, as the first
   conjunct of `Problem.IsYes` does;
3. some set `C` of `fact` elements, with `|C| ≤ |budget|`, is such that the remaining facts
   (`fact` elements outside `C`) contain no `L`-walk.

Walks follow `Problem.HasWalkFrom`. An `a·α`-walk from `u` is a remaining fact `f` with `lab a f`,
`src f u` and `tgt f v`, followed by an `α`-walk from `v` (`Spec.WalkFrom`). The empty word labels
the empty walk, which always exists (`Spec.HasWalk`), as in `Problem.lean`. This holds even for
the empty structure. `Spec.Sat K` is `Q_L` evaluated on the facts in `K`.
Isomorphism invariance is proved directly (`Spec.holds_map`).

## Well-formedness (`Spec.wfSentence q`, semantically `Spec.WF`)

The sentence is a conjunction of twelve first-order clauses. Clauses that range over letters are
finite conjunctions over `Fin q.n`, since `q.n` is fixed. The clauses say:

* the sorts `node`, `fact`, `budget` are pairwise disjoint;
* `src` and `tgt` go from a `fact` to a `node`, and `lab a` marks only facts;
* every fact has exactly one source and exactly one target (`src`, `tgt` total and functional);
* no fact has two different letter labels;
* two facts with the same letter label, the same source and the same target are equal. This
  enforces set semantics. A structure with duplicate facts would be a bag database, an instance
  of `RES_bag`, which `Problem.Instance` cannot represent.

`Spec.realize_wfSentence` proves that the sentence expresses `Spec.WF`.

Some structures are well-formed without being encodings of any instance. All of these are
harmless to the decoder:

* elements of no sort (padding) can be present in any number;
* `node` elements need not be endpoints of facts. Such isolated nodes do not affect walks;
* the number of `budget` elements may exceed the number of facts. This is a threshold that is
  not capped;
* facts *without* a letter label are not subject to the duplicate clause. Such a structure is a
  no-instance whatever its other facts are. Exempting these facts lets every encoded instance,
  even one whose labels outside the alphabet are distinct numbers, be well-formed.

## The encoding (`Spec.encoding q`)

For an instance `I = (D, k)`, the universe `Spec.Univ I` is the disjoint sum

```
{v // v ∈ nodes I} ⊕ {t // t ∈ D} ⊕ Fin (min k |D|) ⊕ Fin (Problem.size I)
```

* **Nodes**: `nodes I` is the set of endpoints of the facts of `D`. Node names are natural numbers
  in `Problem.lean`, but the answer depends only on whether two names are equal. So a node is
  encoded as one element marked `node`, and its numeric name is not represented.
* **Facts**: one element per fact `(v, a, v')` of `D`. `src` links it to the node element `v`,
  `tgt` to the node element `v'`, and it is marked `lab a` when `a < q.n`. A label `a ≥ q.n` is
  not a letter. Such a fact gets no `lab` mark, and only "outside the alphabet" is kept of `a`.
  This is all the answer depends on, because any such fact makes the instance a no-instance.
* **Threshold**: in unary, as the number of elements of a marked set (`budget`). The threshold `k`
  is counted in binary in `Problem.size`, so writing it in unary would break the polynomial bound
  `card_le`. It is therefore first **capped**: replaced by `min k |D|`. This does not change the
  answer, because a contingency set is a subset of `D` and so has at most `|D|` facts. Then
  `|D'| ≤ k ↔ |D'| ≤ min k |D|`. The capped value is at most the number of facts, which is
  polynomial in the size.
* **Padding**: `Problem.size I` elements that belong to no sort and to no relation. They are
  needed for the lower bound `le_card` (no compression). `Problem.size` counts the binary lengths
  of node names, labels and `k`, and these can be arbitrarily larger than the number of
  nodes and facts. An example is a single fact `(2^m, 0, 2^m)`. Exactly `Problem.size I` padding
  elements is the simplest choice that makes both bounds linear. With them,
  `size I ≤ |Univ I| ≤ 5 · size I`, because `|nodes I| ≤ 2|D|`, `min k |D| ≤ |D|` and
  `|D| ≤ size I`.

The encoder `Spec.encRel` is a plain computable `def` that pattern-matches on the summands. The
declared size is `Problem.size` itself, so `Spec.encoding_size` holds by `rfl`.

Every encoded structure is well-formed (`Spec.enc_wf`). `Spec.faithful` proves
`Problem.IsYes q I ↔ (wellFormed q ⊓ problem q) (Univ I)` for every instance `I`. Instances with
labels outside the alphabet are included, and both sides are false for them.

## The decoding (`Spec.decoding q`)

`Spec.decode` takes a presentation `S` (universe `Fin S.card`). It returns `none` unless `S`
satisfies `Spec.WF`, which is decided by a computable `Decidable` instance over the finite universe.
Otherwise it returns the instance `(D, k)` where:

* nodes are named by their index in `Fin S.card`;
* each `fact` element `f` gives the concrete fact `(s, ℓ, t)`. Here `s` and `t` are the indices
  of the first elements `u` with `src f u` and `tgt f u`, found with `List.find?`. `ℓ` is the
  index of the first letter `a` with `lab a f`, or `q.n` (a label outside the alphabet) if there
  is none;
* `k` is the number of `budget` elements, with no cap.

`Spec.decode_sound` proves that a decoded instance is a yes-instance exactly when the presented
structure is a yes-instance of `Spec.problem q`. `Spec.decode_total` proves that every
well-formed presentation decodes.

## Shared correspondence lemma

`Spec.isYes_iff_holds` is a lemma that both `Spec.faithful` and `Spec.decode_sound` use. Its
hypotheses (`Spec.Reads`, injectivity on letter-labeled facts, and the database and threshold
correspondences) describe a finite structure that is read as a database `db` with a threshold
`k`. Its conclusion is that `Problem.IsYes q (db, k)` is equivalent to `Spec.Holds q A`. The
encoding instantiates it with node values as names. The decoding instantiates it with indices as
names.

## Choices, summarized

* Facts are elements, and letters are unary predicates (one per letter of the fixed alphabet).
* Node names are not represented, since only their identity matters.
* Labels outside the alphabet become facts with no letter label.
* The threshold is capped at `|D|` and written in unary as a marked set.
* There are `Problem.size I` unmarked padding elements, so the size bounds hold.
* Well-formedness enforces set semantics (no duplicate letter-labeled facts). It allows
  padding, isolated nodes, and thresholds that are not capped.
* `Spec.problem q` includes `Finite A`, so that the cardinality comparison (`Set.ncard`) is only
  used on finite structures.
