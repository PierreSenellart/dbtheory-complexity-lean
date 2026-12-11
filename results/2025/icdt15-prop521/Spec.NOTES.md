# Notes on Spec.lean

`Spec.lean` states Proposition 5.21 of the published paper ("testing
sdi-dist(q, q′) ≤ 1/k, on input CQs q, q′ and a natural number k ≥ 0 in unary, is
NP-hard and is in Π^p_2") for the concrete problem of `Problem.lean`
(`Problem.Instance`, `Problem.size`, `Problem.IsYes`), using the DescriptiveComplexity
library. The statement is

```lean
def MainStatement : Prop :=
  ((Spec.wellFormed ⊓ Spec.problem) ∈ DescriptiveComplexity.PiP 2) ∧
  DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)
```

It is stated and not proved. All other declarations are proved in full. They use no
`sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Role |
|---|---|
| `Spec.L` | the relational vocabulary (declared with `fo_language`) |
| `Spec.relBool`, `Spec.Univ` | the encoder: the universe and the relations, as computations |
| `Spec.encoding` | the bundled `Encoding Spec.L Problem.Instance`, with both size bounds |
| `Spec.encoding_size` | `encoding.size = Problem.size` (by `rfl`) |
| `Spec.Reads` | how a finite structure is read as a concrete instance |
| `Spec.problem` | the decision problem on structures |
| `Spec.WF`, `Spec.wfSentence`, `Spec.wellFormed` | well-formedness as a proposition, as a first-order sentence (`realize_wfSentence` proves the two equivalent), and as a decision problem |
| `Spec.faithful` | `encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)` |
| `Spec.decode`, `Spec.decoding` | the computable decoder and the bundled `Decoding` |

## The vocabulary

An instance `(q, q′, k)` becomes one structure. It has six sorts of elements, each
marked by a unary relation:

| Symbol | Meaning |
|---|---|
| `atomL a`, `atomR a` | `a` is an atom of the body of `q` (resp. `q′`) |
| `var x` | `x` is a variable |
| `rel r` | `r` is a relation symbol |
| `pos j` | `j` is a position |
| `unit u` | `u` is one of the `k` elements that write `k` in unary |
| `lt j j′` | position `j` comes before position `j′` (a strict linear order) |
| `bit x j` | the number written by the variable or relation symbol `x` has binary digit 1 at the position `j` (weight `2^rank(j)`) |
| `headL j v`, `headR j v` | the answer variable of `q` (resp. `q′`) at position `j` is `v` |
| `atomRel a r` | the relation symbol of atom `a` is `r` |
| `arg a j v` | the argument of atom `a` at position `j` is `v` |

Positions have two uses. They index list entries (answer variables and atom arguments),
and they index binary digits. One linearly ordered set of positions serves both uses.

## The encoding (`Spec.Univ`, `Spec.relBool`)

The universe of the encoding of `i = (q, q′, k)` is the disjoint sum of the following
sets:

* `Fin q.body.length` and `Fin q′.body.length`: one atom element per entry of each body
  list. Duplicate atoms get distinct elements. This is needed for the size bound:
  `Problem.size` counts every entry of the body list, so collapsing duplicates would
  break the bound `le_card`.
* `VarSet i`: one element per number used as a variable anywhere in `q` or `q′`. The
  number `x` used as a variable in both queries gets a single element. The two queries
  are still evaluated independently: each has its own assignment of values to
  variables.
* `RelSet i`: one element per number used as a relation symbol. Relation symbols are
  shared by the two queries, as the common schema requires.
* `Fin M`: the positions, ordered by `<`. Here `M = numPositions i` is the maximum of
  two quantities: the length of the longest list (either answer-variable sequence, or
  any argument list) and the binary length `Nat.size` of the largest variable or
  relation symbol.
* `Fin k`: the unit elements.

The relations are computed by `relBool` from projections (`atomOf?`, `varOf?`, `relOf?`,
`numOf?`, `posOf?`). For example, `arg a j v` holds when `a` is the atom `α`, `j` is
the position `p` and `v` is the variable `x`, with `α.args[p]? = some x`. Likewise,
`bit x j` holds when `x` writes `m`, `j` is position `p`, and `m.testBit p`.

### How numbers are written

* **`k` is written in unary**, as the size of the set of `unit` elements. This is what
  the task asks for, and the size bounds allow it because `Problem.size` counts `k` in
  unary. No cap on `k` is needed.
* **Variables and relation symbols are written in binary**, through `bit` over the
  positions. Writing them in unary is impossible under the size bounds:
  `Problem.size` charges a variable `n` only `binLen n`. A one-atom query that uses
  variable `2^N` has size `Θ(N)`, so a unary universe would break `card_le`. Capping
  does not apply either. These numbers are identifiers, and replacing them with a
  minimum against a bound would merge distinct variables or symbols. Binary is also
  what `le_card` requires: without the digits, a variable `2^N` would cost one element
  while contributing `N` to the size.
* **List lengths are not written separately.** A list of length `n` occupies the first
  `n` positions.

### Size bounds

Both bounds are proved, in `card_univ_le` and `size_le_card`:

* `card (Univ i) ≤ 4 · (size i + 1)` (no padding). Each of the following is at most
  `size i`: the body lengths, the number of distinct variables and relation symbols,
  `M`, and `k`.
* `size i ≤ 20 · (card (Univ i) + 1)^3` (no compression). The number of atoms, every
  list length, `k`, and every binary length are at most `card (Univ i)`. Each list
  therefore has encoding size `O(card²)`, and each query has size `O(card³)`.

## The problem on structures (`Spec.Reads`, `Spec.problem`)

`Spec.problem A` holds when `A` is finite and the concrete instance that `A` writes is
a yes-instance of `Problem.IsYes`. The reading `Reads A i` is defined on every finite
structure, using only the relations of `A`:

* `rank j` is the number of positions before `j` under `lt`, and `numPos` is the number
  of positions.
* `nameOf x = ∑_{r < numPos} [∃ j, pos j ∧ bit x j ∧ rank j = r] · 2^r` is the number
  written by `x`.
* A list written by a relation `H j v` has length equal to the number of positions
  carrying an entry. Its entry of rank `r` is the number written by an entry at the
  position of rank `r`.
* An atom element reads as `⟨number written by its relation symbol, list written by
  arg a⟩`.
* `Reads A i` says the following:
  * the two answer-variable sequences of `i` are the lists written by `headL` and
    `headR`;
  * the bodies of `q` and `q′` have, as sets, exactly the atoms read off the `atomL`
    and `atomR` elements;
  * `k` is the number of `unit` elements.

The bodies are compared as sets. On a structure, the atoms of a query have no order,
and `Problem.IsYes` depends on a body only through its set of atoms (`isYes_congr`).
Every instance related to a finite structure by `Reads` is therefore equidecided
(`problem_iff`).

The reading depends only on the relations, so it is isomorphism-invariant
(`reads_equiv`). This gives `problem` its `iso_invariant` field. It is computed with
classical decidability; `reads_congr_inst` shows that the instances used do not matter.

On a well-formed structure, the reading is exact. Every position has a distinct rank
(`lt` is linear), lists are functional and prefix-closed, and every atom has exactly one
relation symbol. On other structures, the reading follows fixed conventions: the least
candidate value, or `0` when there is none. Those structures are excluded by
`wellFormed` in `wellFormed ⊓ problem`.

### Input conditions belong to the problem, not to well-formedness

`Problem.IsYes` includes `Problem.WellFormed`: consistent arities, safety, and equal
arity of `q` and `q′`. These conditions are part of `problem`, through `IsYes`. They are
not part of `wfSentence`. An input that violates them is still encoded as a well-formed
structure, and that structure is a no-instance, as `Problem.NOTES.md` specifies.
`wfSentence` describes only the shape of an encoding.

## Well-formedness (`Spec.WF`, `Spec.wfSentence`)

`wfSentence` is the conjunction of first-order sentences, each mirrored by a clause of
`WF`:

1. `wfSorts`: every element has exactly one of the six sorts.
2. `wfOrder`: `lt` relates positions only and is irreflexive, transitive and total on
   positions.
3. `wfBits`: `bit` relates a variable or relation symbol to a position.
4. `wfList headL`, `wfList headR`: each `head` relation relates positions to variables,
   is functional, and is prefix-closed (an entry at `j` and `j′ < j` imply an entry at
   `j′`).
5. `wfAtomRel`: `atomRel` relates atoms to relation symbols, and every atom has exactly
   one relation symbol.
6. `wfArgs`: `arg a j v` relates an atom, a position and a variable. For each atom it is
   functional and prefix-closed.
7. `wfNames`: two variables (resp. two relation symbols) with the same binary digits are
   equal.

Two conditions are deliberately **not** required:

* every position is used;
* every variable or relation symbol occurs in some list or atom.

The encoding satisfies all of these, but none is needed for the reading to be exact,
and leaving them out keeps the sentence simple. Clause 7 is not needed for the reading
either: two such elements would simply read as the same variable. It is included
because it holds of every encoding (`enc_wf`). With it, a well-formed structure is
exactly a proper encoding, up to unused elements and the order of the atoms.

The 3-ary atom `arg(a, j, v)` is written in `fo%` through the formula builder `argF`,
whose realization is `realize_argF`.

## Faithfulness and decoding

* `faithful` combines `enc_wf`, which states that every encoding is well-formed, with
  `enc_reads`, which states that the encoding of `i` reads as `i` itself. For
  `enc_reads`, position `p` has rank `p`, each name is recovered from its digits (the
  lemma `sum_testBit`), and the lists and atoms are recovered entry by entry.
* `decode` is a plain computable function on `FinPresentation Spec.L`. It computes the
  same reading as `Reads`, and lists each body in the order of the elements of the
  presentation. It returns `some` on every presentation, so `total` is immediate.
  `sound` follows from `decode_reads` and `problem_iff`.
* The encoder and the decoder run. The `#guard`s at the end of the file evaluate
  `relBool` on a small instance and decode a small presented structure.

## Lean-level choices

* Elements of the encoding are handled through `Spec.encStr`, an instance on `Univ i`
  equal by definition to `encoding.str i`. `faithful` is stated for `encoding.Univ i`
  and switches between the two by `change`.
* The predicates `AtomL`, `IsPos`, `Arg`, … are reducible abbreviations of `RelMap` on
  vector literals, so the decidability instances of a structure apply to them.
