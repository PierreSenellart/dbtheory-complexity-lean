# Notes on Spec.lean

Result: Theorem 27 of Oriol, "Conjunctive Query Containment with Safe Negation and TGD
One-Boundedness" (ICDT 2026), "Deciding CQ¹¬_HT membership is NP-hard". It is stated as

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

This is NP-hardness, for the library's `NP`, of the problem restricted to well-formed
structures. The concrete problem is `Problem.IsYes` on `Problem.Instance` (see
Problem.NOTES.md). `MainStatement` is stated only, not proved. Everything else is proved:
`encoding_size`, `faithful`, the size bounds of `encoding`, and the `sound` and `total` fields
of `decoding`. The encoder (`Spec.relBool`) and the decoder (`Spec.decode`) are plain
computable definitions.

## Vocabulary `Spec.L` (= `FirstOrder.Language.cqNeg`)

| symbol | arity | meaning |
|---|---|---|
| `posAtom a` | 1 | `a` is an entry of the list `pos` |
| `negAtom a` | 1 | `a` is an entry of the list `neg` |
| `var s` | 1 | `s` is an argument slot that holds a variable |
| `cst s` | 1 | `s` is an argument slot that holds a constant |
| `num j` | 1 | `j` is a point of the number line |
| `lt i j` | 2 | `i` comes before `j` on the number line |
| `predBit a j` | 2 | binary digit number `rank j` of the predicate name of entry `a` is 1 |
| `arg a j s` | 3 | the argument of entry `a` at position `rank j` is held by slot `s` |
| `nameBit s j` | 2 | binary digit number `rank j` of the name of the term in slot `s` is 1 |

The *rank* of a point `j` is the number of points before it (`Spec.rank`, a `Nat.card`).

## The encoding (`Spec.encoding`)

For a query `q`, the universe `Spec.Univ q` is `Entry q ⊕ Slot q ⊕ Fin (width q)`:

- **Entries.** `Entry q = Fin q.pos.length ⊕ Fin q.neg.length` has one element per list
  entry. An atom that is repeated in a list gets one element per occurrence. This keeps the
  universe in proportion to `Problem.size`, which counts list entries. It also keeps the
  number of negated entries, which `InCQ1Neg` counts.
- **Slots.** `Slot q` has one element per argument occurrence: a pair of an entry and a
  position in its argument list. A slot is marked `var` or `cst` according to its term. It
  carries the binary digits of the term's name through `nameBit`.
- **Number line.** The number line `Fin (width q)` is ordered by `lt` as `Fin` is.
  `width q` is the largest of the following, over all atoms of `q`: the arity, the binary
  length (`Nat.size`) of the predicate name, and the binary length of each argument's name.
  The point `k` has rank `k`. It is used both as argument position `k` and as binary digit
  `k`.
- **Relations.** `arg a k s` holds when `s` is the slot of entry `a` at position `k`.
  `predBit a k` is `testBit` of the predicate name of `a` at `k`. `nameBit s k` is `testBit`
  of the name of the term in `s` at `k`.

### Numbers: binary for names, unary for arities

Predicate names, variable names and constant names are natural numbers, and `Problem.size`
counts them by binary length. They cannot be written in unary: a single atom whose predicate
name is `2^m` has size about `m`, but would need `2^m` elements, which breaks `card_le`.
Capping does not help either: replacing a name by its minimum with a bound merges distinct
names, and that changes the answer. So names are written in **binary**, on a shared ordered
number line. Arities are written in **unary**, as the number of argument positions. No number
is capped.

Because the names are kept exactly (not only up to renaming), a structure determines the query
it represents. The only things lost are the order of the entries within `pos` and within
`neg`, and whether two occurrences share a slot. `Problem.IsYes` depends on neither
(`Spec.isYes_congr`).

### Size bounds

`encoding.size = Problem.size`, by `rfl`. With `S` the sum of the atom sizes, so that
`Problem.size q = 1 + S`:

- `card_le`: the card is (number of entries) + (number of argument occurrences) +
  `width q`. Each term is at most `S`, so the card is at most `3 · (size + 1)`.
- `le_card`: each atom has size at most `(1 + arity) · (1 + width q)`. Hence
  `size ≤ 1 + (entries + occurrences) · (1 + width) ≤ (card + 1)^2`.

## The problem on structures (`Spec.problem`)

`problem A` holds when `∃ q, Represents A q ∧ Problem.IsYes q`. `Represents A q` says:

- an atom `α` is in `q.pos` exactly when some `posAtom` element of `A` encodes `α`
  (`EncodesAtom`), and the same for `q.neg` with `negAtom`;
- `q.pos.length` (`q.neg.length`) is the number of `posAtom` (`negAtom`) elements.

`EncodesAtom a α` holds when three things hold:

- the `predBit` digits of `a` give `α.pred`;
- the positions `k < α.args.length` are exactly the ranks of points `j` with some
  `arg a j s`;
- every such slot `s` at rank `k` encodes `α.args[k]`.

`EncodesTerm s t` gives a variable if `s` is marked `var`, and a constant otherwise; the
`nameBit` digits of `s` give its name. A number is encoded by digits: bit `k` of `n` is 1
exactly when the relation holds at some point of rank `k`.

Isomorphism invariance holds because every notion is transported along an isomorphism,
including ranks, which are cardinalities. The yes-instance predicate is `Problem.IsYes`
itself. Nothing about `CQ¹¬_HT` is restated on structures.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

A single first-order sentence, which is the conjunction of these conditions (`Spec.WF` is its
reading, by `Spec.realize_wfSentence`):

1. every element has exactly one kind among `posAtom`, `negAtom`, `var`, `cst`, `num`;
2. typing: `lt` only relates points; `predBit` relates an entry to a point; `nameBit` relates a
   slot to a point; `arg a j s` has an entry `a`, a point `j` and a slot `s`;
3. `lt` is a strict linear order of the points (irreflexive, transitive, total on points);
4. for an entry and a position there is at most one slot (`arg` is functional);
5. the argument positions of an entry are downward closed along `lt`.

Every encoded structure satisfies the sentence (`Spec.wf_univ`).

Choices made in the sentence:

- **Allowed (junk that does not change the meaning):**
  - slots used by no `arg` fact, or by several (several argument positions then hold the
    same term);
  - points above every used position and digit;
  - entries without arguments.

  The encoder never produces these. The decoder handles them, and they do not change which
  query is represented.
- **Not required:** that each slot occurs exactly once, or that the number line is no longer
  than needed. These would only shrink the class of well-formed structures. The decoder does
  not need them.

## Decoding (`Spec.decoding`)

`Spec.decode S` first checks a decidable condition `Spec.Good S`: the order, functionality
and downward-closure parts of well-formedness, on the presentation's `Bool` tables. If the
check fails it returns `none`. Otherwise it returns `Spec.queryC S`:

- the positive list holds one atom per `posAtom` element, in the order of `Fin S.card`, and
  the negated list likewise;
- an atom's predicate name is read from its digits, with ranks computed by counting
  (`rankC`);
- its arity is the number of ranks that carry an argument;
- its arguments are found rank by rank (`findFin`), and the term of each slot is read
  (`termC`).

`sound`: a decoded query is represented by the structure, so any query represented by the
same structure has the same answer (`Spec.isYes_of_represents`). `total`: well-formedness
implies `Good`.

The encoder and decoder were run on small queries: decoding a presented encoding gives the
original query back, including repeated entries, a 44-bit constant name, and the empty query.

## Other conventions

- The empty query (no atoms, so width 0) is encoded by the empty structure. It is a
  yes-instance, and `faithful` covers it as well.
- `Spec.L` is an abbreviation for `FirstOrder.Language.cqNeg`, declared with the library's
  `fo_language`.
