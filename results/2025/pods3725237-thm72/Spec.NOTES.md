# Notes on `Spec.lean`

`Spec.lean` states Theorem 7.2 (lower bounds) of Figueira, Morvan, Romero, *Minimizing
Conjunctive Regular Path Queries*: for both classes of queries (`Problem.Param.crpq` and
`Problem.Param.ucrpq`), the variable-minimization problem is ExpSpace-hard. The statement is

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.EXPSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

It is stated, not proved and not assumed. Everything else is proved without `sorry` and
uses only the standard axioms. `scripts/check.sh` prints `CHECK PASSED`.

## Overview

| Declaration | Content |
|---|---|
| `Language.crpqVM`, `Spec.L q` | The vocabulary. It is the same for both values of `q`. |
| `Spec.Represents A i` | The structure `A` represents the instance `i`. |
| `Spec.problem q` | `A` represents some yes-instance: `∃ i, Represents A i ∧ Problem.IsYes q i`. |
| `Spec.wfSentence q`, `Spec.wellFormed q` | The first-order well-formedness sentence, and `DecisionProblem.ofSentence` of it. |
| `Spec.cap` | The instance with its bound and arity capped. `Spec.isYes_cap` proves that this does not change the answer. |
| `Spec.encoding q` | The encoder. Its universe is a finset of tags, and its relations are `Spec.relBoolTag`. |
| `Spec.encoding_size q` | `(encoding q).size = Problem.size`, by `rfl`. |
| `Spec.represents_encoding` | The encoding of `i` represents `cap i`. |
| `Spec.wellFormed_encoding` | Encodings are well formed. |
| `Spec.faithful q` | `IsYes q i ↔ (wellFormed q ⊓ problem q) (encoding of i)`. |
| `Spec.decode`, `Spec.decoding q` | The decoder, and its bundled soundness and totality. |
| `Spec.represents_decRead` | A nonempty well-formed presented structure represents the instance the decoder reads off it. |
| `Spec.isYes_iff_of_represents` | Two instances represented by the same structure have the same answer. |

## The vocabulary `Language.crpqVM`

| Symbol | Arity | Meaning |
|---|---|---|
| `letter z` | 1 | `z` is a letter of the alphabet `A = {0, …, n-1}` |
| `bnd x` | 1 | `x` is one of the elements that count the bound `k` (in unary) |
| `ar x` | 1 | `x` is one of the elements that count the arity of the query (in unary) |
| `disj d` | 1 | `d` is a disjunct (a CRPQ) of the query |
| `before x y` | 2 | the order on the letters, and on the output entries of each disjunct |
| `posOf p d` | 2 | `p` is an entry of the output tuple of disjunct `d` |
| `outVar p x` | 2 | the output entry `p` is the variable `x` |
| `atomOf α d` | 2 | `α` is an atom of disjunct `d` |
| `src α x`, `tgt α y` | 2 | the source and target variables of atom `α` |
| `init α s`, `final α s` | 2 | `s` is an initial (final) state of the NFA of atom `α` |
| `trans α s z s'` | 4 | the NFA of atom `α` has a transition `s —z→ s'` |

## The encoding of an instance `i = (n, Γ, k)`

The universe is a set of tags (`Spec.Tag`), `Spec.univSet i`, made of the following
elements:

* **Letters.** There are `n + 1` elements `letter b`, for `b ≤ n`. The elements with
  `b < n` are marked `letter` and ordered by `before` as `0 < 1 < … < n-1`. The element
  `letter n` is not marked. It stands for every letter `≥ n`: a transition `(p, b, q)` is
  encoded with the letter element `min b n`. This is the capping of a number allowed by
  the task, and it does not change the answer. A letter `≥ n` makes the query not "over
  A", so the instance is a no-instance whatever that letter is. Without this cap, letters
  outside the alphabet (written in binary) could not be written in unary within the size
  bounds. The letter that an element denotes, `Spec.letterVal`, is its rank among the
  letters for `before`, or `n` for an element that is not a letter.
* **The bound `k`, in unary.** The structure has `min k |vars(Γ)|` elements `bnd j`, where
  `|vars(Γ)|` is the number of distinct variables in the query (`Spec.allVars`). `k` is in
  binary in `Problem.size`, so writing it in unary would break the `card_le` bound, and
  `k` is capped first. Capping does not change the answer (`Spec.isYes_cap`). If
  `k ≥ |vars(Γ)|` and the input is well formed, the input query itself is a witness.
* **The arity, in unary.** The structure has `min arity (outCount + 1)` elements `ar j`,
  where `outCount` is the total length of the output tuples. The arity is in binary in
  `Problem.size`, so the same issue arises. Capping does not change the answer (also
  `Spec.isYes_cap`). If the arity is larger than every output length, a query with a
  disjunct is not well formed under either value. A query without disjuncts gives the
  same answer for every arity: it is a yes-instance for UCRPQs and a no-instance for CRPQs.
* **Disjuncts.** One element `disj d` for each entry `d` of the list `Γ.disjuncts`.
  Repeated disjuncts get separate elements, so the number of disjuncts (needed for the
  `length = 1` condition of the CRPQ problem) is kept.
* **Output tuples.** One element `pos d t` for each entry `t` of the output tuple of
  disjunct `d`, with `posOf (pos d t) (disj d)`. The entries of one disjunct are ordered
  by `before` by their index, and `outVar (pos d t) (var x)` holds when the entry is the
  variable `x`. Repeated variables in a tuple are therefore represented.
* **Atoms.** One element `atom d j` for each entry `j` of the atom list of disjunct `d`
  (repetitions kept), with `atomOf`, `src` and `tgt`.
* **Variables.** One element `var x` for each variable name `x` that occurs in the query
  (`Spec.allVars`). The elements are shared between disjuncts. This is harmless, because
  the semantics of each disjunct only uses the variables it mentions.
* **States.** One element `state s` for each state name that occurs in some NFA
  (`Spec.allStates`). The elements are shared between atoms, but `init`, `final` and
  `trans` are indexed by the atom, so the NFAs remain separate. The state set of each NFA
  is the set of states that occur in its lists, as in `Problem.NFAData`.
* **NFAs.** `init α s`, `final α s` and `trans α s z s'` list the initial states, the
  final states and the transitions. Repetitions inside these lists collapse. They do not
  change the language, and the padding below accounts for their size.
* **Padding.** `Problem.size i` elements `pad j`, which are in no relation.

### Size bounds

`Problem.size` writes numbers in binary: variable names, state names and letters can be
large, and lists can contain repetitions. So the elements that represent the instance
can be far fewer than `Problem.size i`. The padding makes `size i ≤ |universe|`, which
gives `le_card`. All other parts have size at most `size i + 1`, except output entries
and atoms, which have at most `size i²` elements each. Hence
`|universe| ≤ 9 (size i + 1)²` (`card_le`, with `c = 9`, `d = 2`). The decoder does not
need any padding, and the problem ignores it.

The encoder (`relBool`) and the decoder (`Spec.decode`) are plain computable
definitions. The `#guard`s at the end of `Spec.lean` run both on a small instance.

## The abstract problem

`Spec.Represents A i` states that the structure `A` represents the instance `i`:

* `A` has `i.alphabetSize` letters, `i.bound` elements marked `bnd`, and
  `i.query.arity` elements marked `ar` (as `Nat.card`s);
* there are an injective enumeration `δ` of the `disj` elements by the disjuncts of
  `i.query`, and namings `V` of the variables and `τ` of the states, injective on the
  variables and states of the query, such that, for every disjunct (`Spec.DisjRep`):
  * the output entries of `δ j`, in the order `before`, are in bijection with the
    entries of its output tuple, with the right variables;
  * every atom of the disjunct is represented by an atom element of `δ j`, and every
    atom element of `δ j` represents an atom of the disjunct (`Spec.AtomRep`): it has
    the right source, target, initial and final states, and its transitions are the
    images of those of the NFA, a letter `b` being read as `min b n`.

`Spec.problem q` holds on `A` when `A` represents a yes-instance of `Problem.IsYes q`.
It is isomorphism-invariant, because `Represents` transports along isomorphisms. The
central lemma `Spec.isYes_iff_of_represents` makes the definition meaningful: two
instances represented by the same structure are both yes-instances or both
no-instances. They have the same alphabet size, bound, arity and number of disjuncts,
they are well formed together (well-formedness can be read on the structure), and when
they are well formed their queries are satisfied by the same tuples. This follows from
two facts. Each disjunct of one is a renaming of the corresponding disjunct of the
other. An NFA and its image under an injective renaming of states recognize the same
language (`Spec.accepts_eq_language_of_image`).

So on every structure that represents an instance, the problem is the concrete problem
on that instance. In particular, it is the concrete problem on every encoding
(`Spec.faithful`) and on every nonempty well-formed structure (`Spec.decoding`).

## Well-formedness

`Spec.wfSentence q` is the conjunction of seven first-order sentences, each written
with the library's `fo%` syntax (`Spec.WFProp` is the same condition as a proposition,
`Spec.realize_wfSentence`):

1. `before` is irreflexive;
2. `before` is transitive;
3. `before` is total on the letters;
4. `before` is total on the output entries of each disjunct;
5. every output entry of a disjunct has exactly one variable (`outVar`);
6. every atom of a disjunct has exactly one source;
7. every atom of a disjunct has exactly one target.

These are exactly the conditions under which the decoder reads a structure correctly.
The letter order (clause 3) is not needed for decoding: without it, letters would simply
be identified by rank. It is included so that well-formed structures have a genuine
alphabet. The sentence does not require more than this, and the decoder and
`Represents` tolerate the following representation junk. Overlapping sorts (an element
both a letter and a disjunct) are read in both roles. `before` facts outside letters and
output entries are ignored, and so are `posOf`/`atomOf` facts that point to
non-disjuncts. Transitions whose letter argument is not a letter read the letter `n`,
which is outside the alphabet. Elements that play no role are ignored.

Every encoded instance is well formed (`Spec.wellFormed_encoding`), so `faithful` holds
for `wellFormed q ⊓ problem q`.

## The decoder

`Spec.decode S` returns `none` when the presented structure is empty or not well formed.
Well-formedness is decided by evaluating `Spec.WFProp` on `Fin S.card`. Otherwise it
returns `Spec.decRead S`, which is built as follows:

* the alphabet size is the number of letters, the bound is the number of `bnd` elements,
  and the arity is the number of `ar` elements;
* the disjuncts are the `disj` elements, in index order;
* for each disjunct, the output tuple lists the variables of its output entries, sorted
  by their rank among the entries of the disjunct for `before`. The atoms are the `atomOf`
  elements, each with its unique source and target and with its NFA, read off `init`,
  `final` and `trans`;
* variables and states are named by their element index, and letters by
  `Spec.letterVal` (computed as `Spec.decLetterVal`).

`Spec.represents_decRead` proves that a nonempty well-formed structure represents
`decRead S`, so soundness follows from `isYes_iff_of_represents`. Totality holds because
the sentence and `WFProp` are equivalent.

## Other choices

* **One vocabulary for both problems.** `Problem.Instance` is the same type for both
  values of the fixed part, so the encoding, the well-formedness sentence and the
  decoder are the same too. Only `Problem.IsYes q` differs, and with it `Spec.problem q`.
* **Repetitions.** Repeated disjuncts, atoms and output entries are kept as separate
  elements. Repeated transitions and repeated initial or final states collapse. None of
  this changes the answer, and the padding takes care of the size.
* **Empty structures.** The decoder rejects the empty structure, which `Decoding` allows
  since totality is only required for nonempty structures. An encoded structure is never
  empty, because it always contains the letter element `letter n`.
