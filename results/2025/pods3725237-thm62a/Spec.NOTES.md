# Notes on `Spec.lean`

Target: Theorem 6.2, first sentence, of Figueira, Morvan, Romero, *Minimizing Conjunctive
Regular Path Queries*: "The minimization problem for CRPQs is ExpSpace-hard". The concrete
problem is the one of `Problem.lean` (`Problem.Instance`, `Problem.size`,
`Problem.IsYes`). The statement is

```lean
def MainStatement : Prop := DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed ⊓ Spec.problem)
```

Everything else in `Spec.lean` is proved in full: `encoding_size` (by `rfl`), `faithful`,
and the bundled `decoding`. The encoder (`Spec.relBool`) and the decoder (`Spec.decode`)
are plain computable definitions. Both have been run on small instances.

## Vocabulary `Spec.L` (= `Language.crpqMin`, symbol prefix `cm`)

| symbol | arity | meaning |
|---|---|---|
| `letter x` | 1 | `x` is a letter of the alphabet |
| `pos p` | 1 | `p` is a position of the output tuple |
| `posLt p q` | 2 | position `p` comes before position `q` |
| `posVar p x` | 2 | the variable at position `p` is `x` |
| `atom e` | 1 | `e` is an atom |
| `src e x`, `tgt e x` | 2 | the source / target variable of atom `e` is `x` |
| `stateOf s e` | 2 | `s` is a state of the NFA of atom `e` |
| `initOf x e`, `initState x s` | 2 | `x` is an entry of the list of initial states of the NFA of `e`, and it designates the state `s` |
| `finalOf x e`, `finalState x s` | 2 | the same for final states |
| `transOf t e` | 2 | `t` is an entry of the list of transitions of the NFA of `e` |
| `transSrc t s`, `transLetter t l`, `transTgt t s` | 2 | the source state, letter and target state of transition `t` |
| `bound x` | 1 | `x` is one of the elements counting the bound `k` |

## The encoding (`Spec.encoding`, universe `Spec.Elt I`)

For an instance `I = (A, γ, k)`, with `A = {0, …, n-1}`, the universe has:

* **letters**: `n` elements `letter a`, marked `letter`. The alphabet size `n` is written
  in unary, as `Problem.size` counts it.
* **variables**: one element per distinct variable of `γ` (`Spec.vars I`: the output
  variables, then the atom variables, with duplicates removed). Variable elements carry no
  marker: they are the elements that `posVar`, `src` and `tgt` point to. A variable *name*
  is a number counted in binary by `Problem.size`, but only its identity matters (renaming
  the variables injectively does not change the answer). So it is not written down: each
  variable is a single element.
* **output positions**: one element per entry of the output list (repetitions included),
  marked `pos`. `posLt` is the order of the list and `posVar` points to the variable of the
  entry. The order is needed because the output is a tuple.
* **atoms**: one element per entry of the atom list, marked `atom`, with `src`/`tgt`
  pointing to its variables. Repeated atoms give distinct elements, so `‖γ‖_at` (the length
  of the list) is the number of atom elements.
* **states**: for the atom at index `j`, `numStates` elements `state j p`, linked to the
  atom by `stateOf`. The number of states is written in unary, as `Problem.size` counts it.
  A state's number is not otherwise represented: it is the element.
* **list entries**: one element per entry of the lists `initial`, `final` and `trans` of
  each NFA (repetitions included). An entry is linked to its atom (`initOf`, `finalOf`,
  `transOf`), and it points to the state or letter it mentions (`initState`, `finalState`,
  `transSrc`, `transLetter`, `transTgt`) *when that state or letter exists*. A state number
  `≥ numStates` or a letter `≥ n` written in an entry gives an entry with a missing link.
* **bound**: `min k ‖γ‖_at` elements marked `bound`. This is the cap allowed by the task.
  Replacing `k` by `min k ‖γ‖_at` does not change the answer (`Spec.isYes_cap`: when
  `k ≥ ‖γ‖_at`, `γ` itself is a witness). The bound is at most the number of atoms, so it
  can be written in unary. Writing `k` itself in unary would break `card_le`, since
  `Problem.size` counts `k` in binary.
* **padding**: `Problem.size I` elements, carrying no relation.

### Why padding, and the size bounds

`Problem.size` counts the binary lengths of the variable names, of `k`, and of every
number written in the NFA lists. In an ill-formed instance, those numbers can be
arbitrarily large. The structure stores none of these binary lengths: variables are
anonymous elements, `k` is capped, and an out-of-range number is just a missing link.
Without padding, an instance such as one atom with a variable named `2^1000`, or
`k = 2^1000`, would have a declared size of about 1000 on a universe of a few elements,
and `le_card` (no compression) would fail. The padding makes the universe at least as
large as the declared size. Each other part has at most `Problem.size I` elements
(binary lengths are `≥ 1`, and `|vars| ≤ |outputs| + 2‖γ‖_at`). Hence

    Problem.size I ≤ |Elt I| ≤ 12 · (Problem.size I + 1),

which discharges `le_card` and `card_le` with linear bounds. `encoding.size` is
`Problem.size` itself, so `encoding_size` is `rfl`.

### Ill-formed instances

`Problem.IsYes` makes an instance whose NFAs mention an undeclared state or a letter
outside the alphabet a no-instance. Its encoding contains an entry with a missing link,
which violates a clause of the well-formedness sentence. Its encoding is therefore not in
`wellFormed`, and so it is a no-instance of `wellFormed ⊓ problem`. Conversely, the
encoding of a well-formed instance satisfies the sentence (`Spec.wfProp_of_wf`).

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

A single first-order sentence, the conjunction of:

1. `posLt` is irreflexive, transitive and total on positions (a strict linear order);
2. every position has exactly one `posVar` target;
3. every atom has exactly one `src` and exactly one `tgt`;
4. every initial-state entry and every final-state entry of the NFA of `e` designates a
   state of `e`;
5. every transition entry of the NFA of `e` has a source state of `e`, a target state of
   `e`, and a letter.

Clauses 1–3 are what the decoder needs. Clauses 4–5 detect the ill-formed instances (see
above). Nothing else is required. Elements in several roles, unmarked elements, variable
elements that no position or atom uses, states owned by several atoms, and links to
elements of the wrong role are all allowed. The semantics below handles them by reading
each relation only where it is meaningful. `Spec.realize_wfSentence` proves that the
sentence says exactly `Spec.WFProp`.

## The problem (`Spec.problem`)

A *reading* of a structure `A` as a concrete instance `I` (`Spec.Reading A I`) consists of:

* a bijection between the letters `Fin n` of `I` and the `letter` elements;
* a bijection between the output positions of `I` and the `pos` elements, which is
  order-preserving for `posLt`;
* a bijection between the atoms of `I` and the `atom` elements;
* for each atom, a bijection between its states and the states of its element;
* a map from variables to elements, injective on the variables of `I`.

Under these maps, `posVar`, `src` and `tgt` must be the functions given by `I`. A state is
in the initial (resp. final) list of `I` iff some entry of its atom designates it, and a
triple `(p, a, q)` is a transition of `I` iff some transition entry of its atom links
those states and that letter. Finally, the query of `I` must be well-formed, and `k` is
the number of `bound` elements.

`problem A` holds when `A` has a reading as some yes-instance of `Problem.IsYes`. The
definition is isomorphism-invariant (`Spec.Reading.map`). All readings of a structure
give the same answer (`Spec.Reading.isYes_of`). The proof goes through `Spec.SatA`, the
satisfaction relation of the query presented by the structure (`Spec.Reading.satisfies_iff`),
and through relabelling letters (`Spec.relabelCRPQ`, `Spec.pullDB`). It does not assume
anything about order or numbering. So `problem` is well defined on every structure that
has a reading, and it is the concrete problem on the structures that represent instances:

* the encoding of a well-formed instance `I` is a reading of `I` with `k` capped
  (`Spec.encReading`), whence `Spec.faithful`;
* every nonempty well-formed structure is a reading of its decoded instance
  (`Spec.decReading`), whence the soundness of the decoder.

Letters, atoms and states are not ordered in the vocabulary, because the answer does not
depend on their numbering. Only the output positions are ordered, because a tuple is.

## The decoding (`Spec.decoding`)

`Spec.decode` returns `none` on the empty structure and on structures that violate
`WFProp`. It checks `WFProp` by brute-force evaluation, since `WFProp` is decidable on
`Fin card`. Otherwise it returns the instance read off the structure:

* letters, atoms, and the states of each atom are numbered in the index order of the
  presentation;
* positions are sorted by `posLt` (a `List.mergeSort` on the position elements);
* each variable is named by the index of its element;
* the initial and final lists and the transition list of each NFA are built from the
  links of the entries, without repetitions;
* `k` is the number of `bound` elements. It is not capped, since the answer does not
  depend on the cap.

`total`: a nonempty structure satisfying `wfSentence` decodes. `sound`: a decoded
instance is a yes-instance iff the structure is in `problem`, because the structure is a
reading of the decoded instance.
