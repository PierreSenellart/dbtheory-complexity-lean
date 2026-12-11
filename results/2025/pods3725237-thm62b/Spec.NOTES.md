# Notes on `Spec.lean`

`Spec.lean` restates Theorem 6.2, second sentence, of Figueira, Morvan, Romero,
*Minimizing Conjunctive Regular Path Queries*, using the DescriptiveComplexity library.
The theorem says: for some fixed alphabet, deciding whether a Boolean CRPQ with four
variables is equivalent to a Boolean CRPQ with a single atom is EXPSPACE-hard. The fixed
part `q : Problem.Param` is the number `p` of letters, and the alphabet is `Fin p`.
`MainStatement` is exactly

    ∃ q, DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)

It is stated, not proved and not assumed. Every other declaration is proved, with no
`sorry` and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
`scripts/check.sh` prints `CHECK PASSED`.

## Vocabulary `Spec.L p`

The vocabulary is relational. Its symbols are the constructors of `Spec.Rel p`:

| symbol | arity | meaning |
| --- | --- | --- |
| `src` | 2 | `src(x, v)`: the atom `x` has source variable `v` |
| `tgt` | 2 | `tgt(x, w)`: the atom `x` has target variable `w` |
| `init` | 2 | `init(x, s)`: `s` is an initial state of the NFA of the atom `x` |
| `final` | 2 | `final(x, s)`: `s` is a final state of the NFA of `x` |
| `trans c`, `c : Fin (p+1)` | 3 | `trans c (x, s, t)`: the NFA of `x` has a transition `s —c→ t` |

For `c < p`, `trans c` is the letter `c` of the alphabet. The extra symbol
`trans (Fin.last p)` stands for every letter number `≥ p`, which is outside the
alphabet (see "Letters" below).

Atoms, variables and states have no sort predicates. An element's role comes only from the
relations it takes part in. The transition, initial and final relations all take the atom as
an argument, so the NFAs of different atoms are kept apart even when they share state
elements.

## The problem on structures (`Spec.problem`, `Spec.Yes`)

The semantics is defined on every structure `A`:

* **Atoms** (`AtomOcc`) are the triples `(x, v, w)` with `src(x, v)` and `tgt(x, w)`.
  Each one is read as the atom `v —L(x)→ w`. An element with several sources or targets
  stands for one atom per (source, target) pair, all with the same language. An element
  with no source or no target stands for no atom.
* **Variables** (`IsVar`) are the elements that are the source or the target of some
  atom.
* **The language `L(x)`** is the language of the Mathlib NFA `nfaOf p x` over `Fin p`.
  Its states are the elements of `A`. Its transitions on letter `c` are `trans c (x,·,·)`,
  its initial states are `init(x,·)`, and its final states are `final(x,·)`.
* **Satisfaction** (`SatIn`) follows the paper and `Problem.Satisfies`. A graph database
  `G` over `Fin p` satisfies the query if some map from the variables to the nodes of `G`
  sends every atom `(x, v, w)` to a path from the image of `v` to the image of `w`, labelled
  by a word of `L(x)`. The shared core is `AbsSat`. `satisfies_iff_absSat` shows that the
  concrete `Problem.Satisfies` is the same notion.
* **Yes-instances** (`Yes`) mirror `Problem.IsYes` conjunct by conjunct:
  * no atom has a `trans (Fin.last p)` transition (`OverAlph`), which matches
    `OverAlphabet`;
  * `Nat.card` of the variables is `≤ 4`, which matches `vars.card ≤ 4`. On infinite
    structures `Nat.card` is `0`, but structures are finite in every use, so this does not
    matter;
  * some concrete `δ : Problem.BoolCRPQ` with at most one atom satisfies
    `∀ G, SatIn A G ↔ Problem.Satisfies G δ`. As in `Problem.lean`, `δ` and the databases
    `G` are concrete objects.

Isomorphism invariance is proved in `yes_iso`. It uses `accepts_eq_of_sim`: a map of states
that commutes with the transitions, maps initial states onto initial states, and preserves
and reflects final states also preserves the accepted language.

## Well-formedness: `wfSentence q = ⊤`

The semantics above gives every finite structure a Boolean CRPQ, and the decoder computes
that CRPQ on every presented structure. So no structure is junk. Following the library's own
precedent (`bwDecoding` for binary subset sum, whose `W` is also `⊤`), the well-formedness
sentence is `⊤` and `wellFormed q` holds on every structure (`wellFormed_holds`). The
following cases would be junk in a sort-based encoding. Here each one has a reading that the
decoder reproduces exactly:

* an element with zero or several sources or targets (zero or several atoms);
* an element that is a variable, a state and an atom at the same time;
* transitions whose endpoints are also variables.

## The encoding (`Spec.encoding`)

For an instance `i`, the universe `Spec.Univ i` is a sum of four blocks:

1. `{v // v ∈ i.vars}`: one element per **distinct variable**.
2. `Fin i.atoms.length`: one element per **entry of the atom list**. Duplicate atoms
   become distinct elements, which does not change the semantics.
3. `{s // s ∈ stateSet i}`: one element per **state number** that occurs anywhere in the
   NFAs of `i`, as a source or target of a transition or as an initial or final state.
   States are local to an NFA in the semantics, and every relation carries its atom, so two
   NFAs that use the same number can share one element without interfering.
4. `Fin (Problem.size i)`: **inert padding** elements, which are in no relation.

The relations come from `Spec.relBool`, a plain computable `def`:

* `src(j, v)` iff `atoms[j].src = v`; `tgt` is similar;
* `init(j, s)` iff `s ∈ atoms[j].lang.init`; `final` is similar;
* `trans c (j, s, t)` iff some transition `(s, a, t)` of `atoms[j].lang.trans` has
  `min a p = c`.

Transitions are stored as a relation, so a transition listed twice is stored once. This
does not change the language.

### Numbers

`Problem.Instance` contains three kinds of numbers. None of them is a quantity whose value
the problem depends on.

* **Variable names and state numbers** are identifiers. The answer depends only on which
  of them are equal: variable identity across atoms, and state identity inside one NFA. A
  unary encoding (a marked set of size equal to the number) is not allowed by the size
  bounds, because the size counts these numbers by their binary length, so a unary encoding
  could be exponentially large. Capping them would merge distinct identifiers and change the
  answer. So each distinct identifier is encoded by its own element, and identity is
  equality of elements. The decoder renames identifiers to element indices. This renaming
  does not change the answer.
* **Letters** are capped. A letter number `a` is replaced by `min a p`. This does not
  change the answer: a letter `≥ p` puts the instance outside the alphabet, so it is a
  no-instance whichever such letter it is. After capping, the letter lies in the fixed
  range `0..p`, and it is written as the index of the relation symbol `trans c`. This is
  the usual encoding of the letters of a fixed alphabet in word structures: one symbol per
  letter. A marked set of size `min a p` attached to every transition would carry the same
  information, but it would need one element per transition and per letter unit, and
  counting would be needed to read it.
* **Bit lengths.** `Problem.size` counts the binary length of every number and one unit
  per list entry, including repeated entries. Representing names by shared elements loses
  this length, and so do merged duplicate transitions. The padding block puts it back: it
  is the size of the instance, written in unary as a block of inert elements. Without it,
  the no-compression bound `le_card` would fail, for example on a one-atom query whose
  variable is named `2^k`.

### Size bounds

`card_univ` gives the cardinality:
`|Univ i| = |vars| + |atoms| + |stateSet| + size i`. The proofs show
`|vars| + |atoms| + |stateSet| ≤ size i`, because every atom contributes at least 3 to the
size and every state occurrence at least 1. So
`size i ≤ |Univ i| ≤ 2 · size i`, which discharges `card_le` with `(2, 1)` and `le_card`
with `(1, 1)`. `encoding_size` holds by `rfl`: the declared size is `Problem.size`.

### Faithfulness (`Spec.faithful`)

`faithful` is proved in full: `Problem.IsYes q i ↔ (wellFormed q ⊓ problem q) (Univ i)`.
It goes through four lemmas:

* `src_enc`, `tgt_enc`, `init_enc`, `final_enc`, `trans_enc` describe the relations of the
  encoded structure;
* `isVar_enc` and `varsEquiv` identify the variables of the structure with `i.vars`;
* `lang_enc` shows that atom `j`'s NFA in the structure accepts the language of
  `atoms[j].lang`. It maps a state number to its element, and a number that occurs nowhere
  to a padding element;
* `overAlph_enc` and `satIn_enc` match the alphabet condition and satisfaction.

## The decoding (`Spec.decoding`)

`dec S = some (decode S)` for every presented structure `S`. The decoder is computable.

* `decode S` lists one atom `⟨v, decNFA S x, w⟩` for every element `x`, every source `v`
  and every target `w` of `x`, scanning `List.finRange` in order. Variables are element
  indices.
* `decNFA S x` has a transition `(s, c, t)` for every `trans c (x, s, t)`; the capped
  symbol `c = p` decodes to the letter number `p`, outside the alphabet. Its initial and
  final states are the indices `s` with `init(x, s)` and `final(x, s)`.

`sound` is `isYes_decode_iff`: `IsYes p (decode S) ↔ Yes p (Fin S.card)`. Its proof follows
the same steps as faithfulness (`mem_decode_atoms`, `mem_decNFA_*`, `lang_dec`, `varsDec`,
`overAlph_dec`, `satIn_dec`). `total` is `rfl`.

The decoded instance is polynomial in the structure. It has at most `n³` atoms, each with
an NFA of at most `(p+1)·n²` transitions, where `n` is the number of elements.

## Testing

On a small instance the encoder and decoder were run with `#eval` in a scratch file outside
the project. The instance had a letter outside the alphabet, large variable names and a state
shared between two NFAs. The round trip gave the expected query: the out-of-alphabet letter
was capped to `p`, and states and variables were renamed to element indices.
