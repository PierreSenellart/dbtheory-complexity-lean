# Notes on Spec.lean

Result: Theorem 1 of N. Francis, *View-Based Query Determinacy for Walk-Based Semantics*
(ICDT 2026): "Determinacy for regular path queries and views is PSpace-hard under all-walks,
trail and shortest walk semantics, even if the automata that define the queries and views
are deterministic". The fixed part `q : Problem.Param` is the semantics. The concrete
problem is `Problem.IsYes q` (see `Problem.NOTES.md`).

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

## Overview of the declarations

| Declaration | Content |
|---|---|
| `Language.rpqViews`, `Spec.L q` | The vocabulary. It is the same for the three semantics. |
| `Spec.WF`, `Spec.wfSentence q`, `Spec.wellFormed q` | Well-formedness: a Lean predicate, the first-order sentence, and the decision problem `DecisionProblem.ofSentence (wfSentence q)`. `realize_wfSentence` proves that the sentence expresses `WF`. |
| `Spec.Presentation`, `Spec.Presents` | A reading of a structure as a concrete instance. |
| `Spec.problem q` | The problem on structures: the structure presents a concrete yes-instance. |
| `Spec.enc`, `Spec.encoding q` | The encoding. `encoding_size` is `rfl`. |
| `Spec.faithful q` | `IsYes q i ↔ (wellFormed q ⊓ problem q) (encoding of i)`. |
| `Spec.decode`, `Spec.decoding q` | The computable decoder and the `Decoding` bundle. |

## The vocabulary

`Language.rpqViews` is declared with the library's `fo_language`. It has these relation
symbols:

| Symbol | Arity | Meaning |
|---|---|---|
| `sym a` | 1 | `a` is a symbol of the alphabet Σ |
| `view x` | 1 | `x` is one of the automata defining the view |
| `query x` | 1 | `x` is the automaton defining the query |
| `stateOf s x` | 2 | `s` is a state of the automaton `x` |
| `trans s a t` | 3 | a transition from state `s` to state `t` reading symbol `a` |
| `init s` | 1 | `s` is an initial state |
| `final s` | 1 | `s` is a final state |

The automaton of a transition, initial state or final state is the automaton of its
states. Because `stateOf` attaches states to automata, a single `trans` relation is
enough for all automata. There is no order in the vocabulary. The numbering of symbols,
states and view automata in a concrete instance is not part of the structure, and
`problem` does not depend on it (see below).

## Well-formedness (`WF`, `wfSentence`)

`wfSentence` is the conjunction of ten first-order clauses. The fields of `WF` restate
them:

1. `query_unique`: exactly one element satisfies `query`.
2. `kind`: every element is a symbol, a view automaton, the query automaton, or a state
   (it has an automaton under `stateOf`).
3. `disjoint`: `sym`, `view` and `query` are pairwise disjoint.
4. `stateOf_typed`: if `stateOf s x`, then `s` is not a symbol and not an automaton, and
   `x` is a view automaton or the query automaton.
5. `stateOf_unique`: every state belongs to only one automaton.
6. `trans_typed`: if `trans s a t`, then `a` is a symbol and `s`, `t` are states of the
   same automaton.
7. `init_typed`: initial states are states.
8. `final_typed`: final states are states.
9. `init_det`: determinism, so an automaton has at most one initial state (`|I| ≤ 1`).
10. `trans_det`: determinism, so `trans s a t` and `trans s a t'` imply `t = t'`
    (`|Δ(q, a)| ≤ 1`). States determine their automaton, so this is per automaton.

Clauses 1–8 make the elements a partition into symbols, view automata, the query
automaton, and states, each state belonging to one automaton, with every tuple well
typed. Up to isomorphism, the structures satisfying 1–8 are meant to be the encodings of
well-formed instances (`Problem.Instance.WellFormed`). This is not stated as a Lean
theorem. What is proved is faithfulness of the encoding and totality and soundness of the
decoding (below). Clauses 9–10 are the restriction of Theorem 1
to deterministic automata. Both determinism conditions are first-order, so the restriction
is part of well-formedness: `wellFormed q ⊓ problem q` is the problem on structures
encoding deterministic instances. (`Problem.IsYes` also requires determinism, so
`problem` holds only on structures presenting deterministic instances.)

`wfSentence q` does not depend on `q`.

## The problem on structures (`Presentation`, `Presents`, `problem`)

`Presentation i A` reads the structure `A` as the concrete instance `i`. It consists of:

* an injective numbering `sym` of the symbols of `A` by `0, …, |Σ| - 1`;
* the unique `query` element `qry`;
* an injective numbering `vw` of the `view` elements by the positions `0, …, n - 1` of
  `i.view`;
* for each automaton `o` of `i`, an injective numbering `st o` of the states of the
  corresponding automaton of `A` by `0, …, |S| - 1`. `aut i o` is the query for
  `o = none` and the `r`-th view automaton for `o = some r`.

The transitions, initial states and final states of each automaton of `i` must be exactly
those of `A` read through these numberings. `Presents i A` also requires `i` to be well
formed (all identifiers in range).

`problem q A` holds iff `∃ i, Presents i A ∧ Problem.IsYes q i`. The semantics of
determinacy (databases, walks, the three semantics) is therefore the one of
`Problem.lean`. It is not restated on structures. The following facts are proved:

* `problem` is isomorphism-invariant (`Presentation.map` transports a presentation along
  an isomorphism).
* The answer does not depend on the presentation (`isYes_of_presents`). Two instances
  presented by the same structure have the same number of symbols and of view automata,
  and they differ only by:
  - a permutation of the alphabet `{0, …, |Σ| - 1}`;
  - a renaming of the states of each automaton;
  - a permutation of the view list.

  Determinacy is invariant under these changes (`determines_of_langRenamed`). Renaming
  states does not change the language of an automaton (`Renamed.langRenamed`). A
  permutation of the alphabet is matched by relabeling the edges of the databases, which
  maps answers bijectively onto answers under each of the three semantics
  (`mem_answers_relabel`). Determinacy only quantifies over the members of the view.
  Determinism is preserved by renaming (`Renamed.deterministic`).

So `problem_iff_of_presents`: if `A` presents `i`, then `problem q A ↔ IsYes q i`.

`problem` ignores tuples that a presentation does not read, such as transitions between
states of different automata or `stateOf` pointing to a non-automaton. Well-formedness
excludes these structures.

## The encoding (`Univ`, `encRel`, `enc`)

### Universe

For an instance `i` with view `[V₀, …, V_{n-1}]` and query `Q`, the automata are indexed
by `Option (Fin n)` (`aut i none = Q`, `aut i (some r) = V_r`). The universe is

```
Univ i = Fin (symIds i) ⊕ Option (Fin n) ⊕ (Σ o, Fin (stateIds (aut i o)))
```

with three kinds of elements:

* symbol identifiers `0, …, symIds i - 1`;
* one element per automaton: `none` for the query, `some r` for the view automaton at
  position `r`. Every position of the view list gets its own element, so an automaton
  listed twice is encoded twice. This keeps the encoding from compressing `size`, which
  counts every list entry;
* state identifiers `0, …, stateIds A - 1` for each automaton `A`.

### Relations

* `sym a` iff `a < |Σ|`: the size of the marked set `sym` is the number `|Σ|`, in unary.
* `view (some r)`, `query none`.
* `stateOf (o, p) o` iff `p < |S|` for the automaton `o`. The number of states of each
  automaton is the size of the marked set of its states, in unary.
* `trans (o, p) a (o, p')` iff some transition `(x, y, z)` of `aut i o` has
  `capState x = p`, `capSym y = a` and `capState z = p'`.
* `init (o, p)` (resp. `final (o, p)`) iff some initial (resp. final) state `x` of
  `aut i o` has `capState x = p`.

### Capping of identifiers

State identifiers and symbols occur in transitions, initial and final states, and
`Problem.size` counts them in binary. In a well-formed instance they are below `|S|`
(resp. `|Σ|`), which is counted in unary, so they are elements of the universe. An
ill-formed instance may mention arbitrarily large identifiers. The universe must then
grow with their binary length, or the bound `le_card` (size polynomial in the universe)
fails. The encoder therefore caps them, following the task's convention:

* `stateBound A` is one more than the largest state identifier occurring in `A` (`0` if
  none). The automaton gets `stateIds A = min (max |S| (stateBound A)) (size A)` state
  identifiers. A state identifier `x` is written `capState A x = min x (stateIds A - 1)`.
* `symBound i` is one more than the largest symbol occurring in a transition. The
  instance gets `symIds i = min (max |Σ| (symBound i)) (size i)` symbol identifiers. A
  symbol `y` is written `capSym i y = min y (symIds i - 1)`.

The caps are the sizes of the automaton and of the instance, which are polynomial in the
size. Capping does not change the answer:

* An in-range identifier (`x < |S|`, `y < |Σ|`) is unchanged.
* An out-of-range identifier stays out of range: it becomes an element of the right kind
  that is not marked by `stateOf` (resp. `sym`) (`capState_spec`, `capSym_spec`). The
  structure then violates `trans_typed`, `init_typed` or `final_typed`, so it is not well
  formed, which matches `IsYes` being false on ill-formed instances (`wellFormed_of_enc`).

For a well-formed instance there is nothing to cap: `symIds i = |Σ|` and
`stateIds A = |S|` (`symIds_eq`, `stateIds_eq`). Its encoding has exactly `|Σ|` symbols,
`n + 1` automata and `|S|` states per automaton, and no other elements.

### Size bounds

`enc.size = Problem.size` (so `encoding_size` is `rfl`). With `C = Nat.card (Univ i)`:

* `card_le`: `C ≤ 3 * (size i + 1)` (`card_le_size`). Each part of the universe is bounded
  by the size: `symIds ≤ size i`, `n + 1 ≤ size i`, and `stateIds A ≤ size A`.
* `le_card`: `size i ≤ 9 * (C + 1) ^ 5` (`size_le_card`). For each automaton
  (`aut_size_le_card`), either a cap is reached and the universe has at least `size A`
  elements, or all identifiers are below `C`. In the second case there are at most `C³`
  transitions, each of binary length at most `3C`, and at most `C` initial and `C` final
  states.

### Computability

`encRel` is a plain `def`. It decides bounded quantifications over the finsets of the
instance. `scripts/CheckSpec.lean` compiles it.

## Faithfulness (`faithful`)

For every instance `i`, `IsYes q i ↔ wellFormed q (Univ i) ∧ problem q (Univ i)`.

* If `i` is a yes-instance, it is well formed and deterministic, so its encoding
  satisfies `WF` (`enc_WF`). The canonical presentation `encPresentation` shows that the
  encoding presents `i`, so `problem` holds.
* If the encoding is well formed, `i` is well formed (`wellFormed_of_enc`). The encoding
  then presents `i`, and `problem` on it is `IsYes q i` (`problem_iff_of_presents`).

## The decoding (`decode`, `decoding`)

`decode S` reads a presented structure `S` (`FinPresentation`, universe `Fin S.card`):

* It returns `none` unless exactly one element `qa` satisfies `query`.
* Otherwise it returns `decodeAt S qa`, which has:
  - `numSymbols` = the number of `sym` elements;
  - `view` = the `view` elements in increasing order, each decoded by `decodeAut`;
  - `query` = `decodeAut S qa`.
* `decodeAut S x` has `numStates` = the number of states of `x`. Its states and the
  symbols are numbered by their rank in increasing order (`rank`, `elemAt`). Its
  transitions, initial and final states are the `trans`, `init` and `final` tuples on the
  states of `x` (and on `sym` elements for transitions), read through these numberings.

Properties:

* Soundness (`decode_sound`): whenever `decode S = some i`, `S` presents `i`
  (`decodePresentation`, `decodeAt_wellFormed`), so `IsYes q i ↔ problem q (Fin S.card)`.
  This holds for every structure with exactly one query element, well formed or not.
* Totality (`decode_total`): a well-formed structure has exactly one query element, so it
  decodes.

`decode` is a plain `def` using `Finset.filter`, `Finset.sort`, `List.idxOf` and
`Finset.image`. `scripts/CheckSpec.lean` compiles it.

A small instance was used as a test during development. It had two symbols, a view of
three automata (one listed twice) and a query. Its encoding (14 elements), presented in
the order of `Univ`, decodes back to exactly the same instance. This test is not part of
`Spec.lean`.

## Other choices

* **Same vocabulary, sentence, encoding and decoder for all semantics.** Only `problem`
  depends on `q`, through `Problem.IsYes q`.
* **Determinism in well-formedness.** The restriction to deterministic automata is a
  first-order condition on the structure (clauses 9–10), so it is part of `wfSentence`.
  Non-deterministic instances are encoded faithfully as structures that are not well
  formed.
* **No junk elements.** `kind` asks every element to have a role. The encoding of a
  well-formed instance has no other elements. The only extra elements in an encoding are
  the capped out-of-range identifiers of ill-formed instances, and these make the
  structure ill formed.
* **Empty view, automata without states.** These are allowed, as in `Problem.lean`. An
  automaton element with no states is still an element (`view` or `query`), and an empty
  alphabet is an empty `sym` set.
