# Notes on `Spec.lean`

`Spec.lean` states Corollary 5.4 of the paper (minimization of UCRPQs is ExpSpace-complete)
for the decision problem of `Problem.lean`, using the DescriptiveComplexity library:

```lean
def MainStatement : Prop := DescriptiveComplexity.EXPSPACE.Complete (Spec.wellFormed ⊓ Spec.problem)
```

`MainStatement` is neither proved nor assumed. Everything else is proved without `sorry` and
without new axioms: `encoding_size`, `faithful` and `decoding` use only `propext`,
`Classical.choice` and `Quot.sound`. The encoder (`Spec.encRel`/`Spec.eltRel`) and the
decoder (`Spec.dec`) are plain computable definitions, and `#guard` tests at the end of the
file run them.

## Changes from the previous statement

The previous statement (`previous/`) was rejected by the lint of the encoder: the ranges
`List.range (capArity I)` and `List.range (capK I)` in `Spec.eltList` have bounds that
the linter does not recognize as counts. The capped values are minima with sums over
the disjuncts (`totalOut`, `totalAtoms`), and the linter does not read those sums as counts.

The only change is the addition of two size certificates at the end of `Spec.lean`, in the
namespace `Spec.Bound`:

* `Spec.Bound.capArity_le : ∀ I, capArity I ≤ Problem.size I + 1`;
* `Spec.Bound.capK_le : ∀ I, capK I ≤ Problem.size I + 1`.

These follow from `capArity I ≤ totalOut + 1`, `capK I ≤ totalAtoms`, and
`totalOut, totalAtoms ≤ ‖Γ‖ ≤ Problem.size I` (`Spec.totalOut_bound`,
`Spec.totalAtoms_bound`). They take no hypothesis. With them, both range bounds are counts,
and the lint reports no flag on either side.

All of these are unchanged from the previous statement: the vocabulary, the problem on
structures, the well-formedness sentence, the encoding, the decoder and every other
definition and proof.

## Vocabulary `Spec.L`

| symbol | arity | meaning |
|---|---|---|
| `alph a` | 1 | the letter `a` belongs to the alphabet 𝔸 |
| `disj d` | 1 | `d` is a disjunct (a CRPQ) of Γ |
| `out o d` | 2 | `o` is an entry of the output tuple of `d` |
| `outVar o x` | 2 | the output entry `o` is the variable `x` |
| `outLt o o'` | 2 | the output entry `o` comes before `o'` in the tuple |
| `atom t d` | 2 | `t` is an atom of `d` |
| `src t x`, `tgt t x` | 2 | the source / target variable of the atom `t` is `x` |
| `state t q` | 2 | `q` is a *declared* state of the automaton of `t` (in Problem.lean's terms, `q < numStates`) |
| `init t q`, `final t q` | 2 | `q` is an initial / final state of the automaton of `t` |
| `trans t p a q` | 4 | the automaton of `t` has the transition `p —a→ q` |
| `arity u` | 1 | `u` is an arity unit; the arity is the number of arity units |
| `bound u` | 1 | `u` is a bound unit; `k` is the number of bound units |

Variables, letters and states have no sort predicate of their own. A variable is any element
that some `outVar`, `src` or `tgt` fact uses. A letter is an element marked `alph`, or one
used as the label of a transition. The states of the automaton of `t` are the elements that
some `init t ·`, `final t ·` or `trans t · · ·` fact uses.

## The encoding (`Spec.encoding`)

The universe of the encoding of `I` is `{e // e ∈ elems I}`. Here `elems I` is a finite set
of values of the inductive type `Spec.Elt`, and each element is tagged by the object it
stands for:

* `letter a`: one per letter of 𝔸 and one per letter that labels a transition of Γ.
  `alph` holds exactly on the letters of 𝔸. A transition letter outside 𝔸 thus becomes an
  element that is not marked `alph`.
* `disj γ`: one per CRPQ of Γ.
* `out γ i`: one per position `i < |outputs(γ)|` of the output tuple of `γ`. `outVar` links
  it to `var γ outputs(γ)[i]`, and `outLt (out γ i) (out γ j)` holds iff `i < j`.
  Repetitions in the tuple are kept, since they are distinct positions.
* `var γ x`: one per variable `x ∈ vars(γ)`.
* `atom γ a`: one per atom `a` of `γ`, with `src`/`tgt` to `var γ a.src` and `var γ a.tgt`.
* `state γ a q`: one per state `q` *mentioned* by the automaton of `a` (an initial state, a
  final state, or an endpoint of a transition). Then:
  * `state (atom γ a) (state γ a q)` iff `q < numStates`;
  * `init`/`final` iff `q` is in the initial/final list;
  * `trans (atom γ a) (state γ a p) (letter b) (state γ a q)` iff `(p, b, q)` is a transition.
* `arityU i` for `i < capArity I` and `boundU i` for `i < capK I`: the arity and the bound in
  unary.
* `pad i` for `i < size I`: padding elements, with no relation.

### Choices made, and why each preserves the answer

1. **Names are elements, not numbers.** Letters, variables and states are names. The question
   depends only on whether two names are equal. The encoding therefore gives each name one
   element and keeps no record of its numeric value. Letters are global; a variable belongs
   to its CRPQ; a state belongs to its atom.
   Writing names in unary is ruled out by the size bounds, since a name with `n` bits would
   need `2ⁿ` elements. Capping a name would merge distinct names, which changes the answer.
   That renaming does not change the answer is a proved theorem, not an assumption
   (`Spec.isYes_of_rep`, below).
2. **The number of states.** `numStates` is used only in the condition "every mentioned state
   is `< numStates`". The encoding keeps only the mentioned states and marks the declared
   ones with `state t ·`. This is the unary encoding of the number of states once two
   answer-preserving steps are made:
   * rename the states so that the declared mentioned states are `0, …, m−1` and the others
     come after them;
   * replace `numStates` by `m`.

   The marked set then has `m` elements. Unmentioned states do not affect the language or
   well-formedness, so they are dropped. `numStates` itself cannot be written in unary,
   since it is counted in binary in the size and could be exponential. Capping it alone
   (without renaming) could change the answer.
3. **Arity: capped, then unary.** `capArity I = min(arity, totalOut + 1)`, where `totalOut`
   is the total length of the output tuples, at most the size of the instance. When the arity
   exceeds `totalOut`, both it and its capped value are larger than every output tuple. So:
   * if Γ has a disjunct, both are no-instances (a disjunct has the wrong arity);
   * if Γ has no disjunct, both are yes-instances (Δ = Γ).

   This is `Spec.isYes_capInst`.
   The cap is at most `size I + 1` (`Spec.Bound.capArity_le`).
4. **`k`: capped, then unary.** `capK I = min(k, totalAtoms)`, where `totalAtoms` is the
   total number of atoms of Γ, at most the size. Whenever `k ≥ totalAtoms`, the instance is
   a yes-instance iff Γ is well formed (take Δ = Γ). So capping does not change the answer
   (`Spec.isYes_of_ge`, `Spec.isYes_capInst`). The cap is at most `size I + 1`
   (`Spec.Bound.capK_le`).
5. **Lists become sets, except output tuples.** The encoding collapses the order and the
   repetitions of these lists:
   * disjuncts (equal CRPQs share their elements);
   * atoms of a CRPQ;
   * initial states, final states and transitions.

   The semantics of `Problem.lean` reads all of them only through membership. Output tuples
   keep their order and repetitions (point above on `out`).
6. **Padding.** `Problem.size` counts the binary length of every name, with repetitions.
   Representing names by single elements (point 1) and lists by sets (point 5) would leave
   the universe much smaller than the size: for example, the alphabet `{2¹⁰⁰⁰}` and an empty
   query give size about 1000 but only a few elements. That would break the no-compression
   bound `le_card`. So the encoding adds `size I` padding elements, related to nothing.
   Problem and well-formedness both ignore them. The universe is then linear in the size:
   * `size I ≤ |universe|` (`Spec.le_card_elems`);
   * `|universe| ≤ 6 · (size I + 1)` (`Spec.card_elems_le`).
7. **Well-formedness of the instance belongs to the problem, not to `wfSentence`.** Following
   Problem.NOTES.md, a UCRPQ that is not well formed is a no-instance. It is encoded as is:
   * a transition letter outside 𝔸 is a letter element not marked `alph`;
   * a state `≥ numStates` is a state element not marked `state`;
   * an output tuple of the wrong length is still encoded entry by entry.

   `problem` then answers no on such structures.

## The problem on structures (`Spec.problem`)

`Spec.Rep A I` says that the structure `A` *represents* the concrete instance `I`. It holds
when there is a map `lm` from the letters of `I` (the alphabet and the transition letters)
to elements of `A` such that:

* `lm` is injective, and `alph (lm a)` holds iff `a ∈ 𝔸`;
* every `alph` element is `lm a` for some `a ∈ 𝔸`;
* every CRPQ of Γ is represented by some `disj` element of `A`, and every `disj` element
  represents some CRPQ of Γ (`Spec.RepC`). For a disjunct `d` and a CRPQ `γ`, this means
  there are injective maps from the variables of `γ` and from the positions of its output
  tuple into `A` such that:
  * the output entries of `d` are the images of the positions, ordered by `outLt` as the
    positions are, and each carries the image of its variable;
  * every atom of `γ` corresponds to an atom of `d` with the same (mapped) source and target
    and a represented automaton (`Spec.RepAtom`, `Spec.RepN`), and conversely. An automaton
    is represented when an injective map of its mentioned states makes `init`, `final` and
    `trans` the images of the initial states, final states and transitions, and makes
    `state` hold exactly on the states `< numStates`;
* the number of arity units is the arity, and the number of bound units is `k`.

`problem A` holds iff `A` represents some yes-instance:
`problem A := ∃ I, Rep A I ∧ Problem.IsYes I`. Its isomorphism invariance is proved by
transporting `Rep` along isomorphisms (`Spec.rep_e`).

`Spec.isYes_of_rep` proves that two instances represented by the same structure are both
yes-instances or both no-instances. The proof compares both instances to a semantics read
directly on the structure:
* `Spec.SatA`, `Spec.QA`: satisfaction of the query, on graph databases whose edge labels are
  elements of the structure;
* `Spec.WFA`: well-formedness.

It then carries the target UCRPQ Δ across the letter renaming between the two instances
(`Spec.sat_mapUCRPQ`, `Spec.wf_mapUCRPQ`). Hence `problem A ↔ IsYes I` whenever
`Rep A I` holds (`Spec.problem_iff_of_rep`).

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is the conjunction of six first-order sentences:

* every output entry has exactly one variable (`wfOutVar`);
* every atom has exactly one source (`wfSrc`) and exactly one target (`wfTgt`);
* `outLt` is irreflexive (`wfIrrefl`) and transitive (`wfTrans`);
* any two output entries of the same disjunct are equal or comparable (`wfTotal`).

So the output entries of each disjunct form a finite strict linear order: the positions of
the tuple. Its meaning is `Spec.WFProp` (`Spec.realize_wfSentence`). Nothing else is
required:
* elements with no role, such as padding, are allowed;
* elements may be shared between disjuncts or atoms;
* entries and atoms of non-`disj` elements are ignored;
* states that are not mentioned are ignored.

Every encoded instance is well formed (`Spec.wfProp_enc`).

## Faithfulness (`Spec.faithful`)

For every instance `I`:
* the encoding of `I` represents `capInst I` (`Spec.rep_enc`);
* `IsYes (capInst I) ↔ IsYes I` (`Spec.isYes_capInst`);
* the encoding is well formed.

Hence `IsYes I ↔ (wellFormed ⊓ problem) (encoding.Univ I)`.

## The decoder (`Spec.decoding`)

`Spec.dec S` returns `none` if the presented structure is empty or not well formed (a
decidable restatement of `WFProp`, `Spec.WFPropB`). Otherwise it returns `Spec.readInst S`:

* **Alphabet:** the indices of the `alph` elements.
* **Disjuncts:** one CRPQ per `disj` element.
  * Its output tuple lists the variables of its output entries, in the order of their rank:
    the rank of an entry is the number of entries before it.
  * Its atoms are the `atom` elements of the disjunct, with their unique source and target.
* **Variables and letters** are named by their indices.
* **Automata.** The automaton of an atom `t` has `numStates = |S|`. A declared state `e` is
  named `e`, and an undeclared one `|S| + e`, so that "declared" is "`< numStates`". Its
  lists are read off `init t ·`, `final t ·` and `trans t · · ·`.
* **Arity and `k`:** the numbers of arity units and of bound units.

Every nonempty well-formed structure represents the decoded instance (`Spec.rep_dec`), which
gives soundness. Totality follows from `realize_wfSentence`.
