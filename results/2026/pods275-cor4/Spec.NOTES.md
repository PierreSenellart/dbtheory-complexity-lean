# Notes on Spec.lean

Statement of Corollary 4 (Marcinkowski, Ostropolski-Nalewaja): the problem "given Boolean CQs
`φ_s`, `φ_b`, does `(φ_s ∨ φ_s) ≤^nt_∀ φ_b` hold?" is undecidable, stated as

    def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is stated, neither proved nor assumed. Everything else (`encoding_size`,
`faithful`, `decoding`, the size bounds inside `encoding`, and the isomorphism invariance of
`problem`) is proved with no `sorry` and only the standard axioms.

## Vocabulary `Spec.L`

Ten relation symbols, declared with the library's `fo_language`:

| Symbol | Arity | Meaning |
|---|---|---|
| `atomS(e)` | 1 | `e` is an atom occurrence of `φ_s` |
| `atomB(e)` | 1 | `e` is an atom occurrence of `φ_b` |
| `pos(j)` | 1 | `j` is a position |
| `lt(j, j')` | 2 | position `j` comes before position `j'` |
| `relBit(e, j)` | 2 | the bit of weight `2^rank(j)` of the relation symbol of `e` is 1 |
| `argVar(e, j)` | 2 | the argument of `e` in slot `rank(j)` is a variable |
| `argConst(e, j)` | 2 | … is an ordinary constant |
| `argMars(e, j)` | 2 | … is ♂ |
| `argVenus(e, j)` | 2 | … is ♀ |
| `argBit(e, j, b)` | 3 | the bit of weight `2^rank(b)` of the index of the argument of `e` in slot `rank(j)` is 1 |

`rank(j)` is the number of positions before `j` in `lt`.

## The encoding (`Spec.encoding`)

For an instance `i = (φ_s, φ_b)`, the universe is
`Univ i = Fin |φ_s| ⊕ Fin |φ_b| ⊕ Fin (width i)`:

* **Atom occurrences.** There is one element for each entry of the list `φ_s`, marked `atomS`,
  and one for each entry of `φ_b`, marked `atomB`. These are occurrences, so a repeated atom gets
  one element per occurrence. `Problem.size` counts every occurrence. If repeated atoms shared
  one element, the declared size could grow without bound while the universe stayed fixed, and
  the no-compression bound `le_card` would fail.
* **Positions.** There are `width i` positions `0, …, width i − 1`, marked `pos` and ordered by
  `lt` (the order of `Fin`). Position `j` serves two purposes: it is argument slot `j` of an
  atom, and it is the bit of weight `2^j` of a binary number. `width i` is the largest
  `atomWidth` over all atoms of both queries. `atomWidth a` is the maximum of the arity of `a`,
  the binary length (`Nat.size`) of its relation symbol, and the binary lengths of the indices
  of its variable and constant arguments (0 for ♂ and ♀). This is exactly the number of
  positions needed to write every slot and every bit.
* **Relation symbols and term indices in binary.** Relation symbols, variable indices and
  constant indices are natural numbers. `Problem.size` counts their binary length (as
  `Problem.NOTES.md` specifies), so they are written in binary over the positions:
  `relBit(e, j)` iff `testBit a.rel j`, and `argBit(e, j, b)` iff `testBit idx b`, where `idx`
  is the index of the argument in slot `j`.
* **No term or name elements.** Variables and constants are not elements of the universe. A
  variable is identified by its index, so two occurrences are the same variable exactly when
  their binary codes are equal. This is how the concrete instance itself identifies them: by
  their numbers.

### Why binary rather than unary (and no capping)

The task asks for unary encodings (a marked set) wherever the size bounds allow. The numbers in
an instance are the indices of relation symbols, variables and constants. `Problem.size` counts
their binary length, so the single atom `R_{2^k}()` has size `k + 2`. A unary encoding would
need `2^k` elements and break the no-padding bound `card_le`. Capping an index at a polynomial
bound would make distinct symbols, variables or constants equal, which changes the answer, so
capping is not allowed here. The indices are therefore written in binary, one position per bit.
The remaining numbers (arities, argument slots, bit weights) are written in unary, as positions.

### Size bounds

* `encoding.size` is `Problem.size` by definition (`encoding_size` is `rfl`).
* `card_le` (linear): `|φ_s| + |φ_b| + width i ≤ 3 · size i`. Every atom has size ≥ 1, and
  `atomWidth a ≤ Atom.size a ≤ size i`.
* `le_card` (cubic): every atom has `Atom.size a ≤ 2 (width i + 1)^2`, so
  `size i ≤ (|φ_s| + |φ_b|) · 2 (width i + 1)^2 ≤ 2 (card + 1)^3`.

### Computability

`Spec.relBool` (wrapped into `encoding.relBool`) is a plain `def` built from list indexing and
`Nat.testBit`, and `scripts/CheckSpec.lean` compiles it. Encoding a sample instance, presenting
it as a `FinPresentation`, and decoding it with `Spec.dec` gave back the original instance
exactly (checked with `#eval` during development; these tests are not in the file).

## The problem on structures (`Spec.problem`)

`Spec.Reads A i` says that the structure `A` reads as the instance `i`:

* `CodeIs P x`: the 1-bits of `x` are exactly the ranks of the positions satisfying `P`.
* `TermAt e j τ`: the argument of `e` in slot `j` is `τ`. The kinds are tried in the order
  variable, ordinary constant, ♂, ♀, so every slot has at most one reading.
* `AtomIs e a`: `e`'s relation bits code `a.rel`; every position where `e` has an argument has
  rank below the arity of `a`; for every `k` below the arity there is a position of rank `k`, and
  at every position of rank `k`, `e` has the argument `a.args[k]`.
* `Reads A i`: the atoms of `i.phiS` (resp. `i.phiB`) are exactly the atoms read off the
  elements marked `atomS` (resp. `atomB`).

`problem A` is `∃ i, Reads A i ∧ Problem.IsYes i`. All structures that read as an instance
read as instances with the same sets of atoms. `Problem.IsYes` depends only on these sets
(`Hom` and `var(φ)` depend only on which atoms occur), so this definition has no hidden choice
(`holds_iff_of_reads`). Its isomorphism invariance is proved by transporting every predicate,
`rank` included, along the isomorphism.

`problem` uses no well-formedness. It is defined on every structure, with these junk
conventions:

* An element marked both `atomS` and `atomB` is an atom of both queries.
* A slot with several kinds reads as the first one in the order above.
* Bits or arguments placed at non-positions, and relation bits or arguments of elements that
  are not atoms, are ignored.
* A structure that reads as no instance is a no-instance.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

A first-order sentence, the conjunction of:

1. `lt` is irreflexive on positions;
2. `lt` is transitive on positions;
3. `lt` is total on positions (so, with 1–2, a strict linear order on the positions; on a finite
   structure, ranks are then `0, …, K − 1`);
4. for every element `e`, the positions where `e` has an argument (of any kind) form an initial
   segment of `lt`: if `e` has an argument at position `z` and `y` comes before `z`, then `e`
   has an argument at `y`.

These are the only conditions the decoder needs. Everything else is handled by the junk
conventions above, so `wfSentence` is kept as weak as possible. For example, it does not require
the sorts to be disjoint or distinct variables to have distinct codes. Every encoded instance
satisfies it (`wf_enc`). It is stated as `WF` in Lean terms, and `realize_wfSentence` proves the
equivalence.

## The decoding (`Spec.decoding`)

`Spec.dec` is a plain computable function on `FinPresentation Spec.L`:

* It checks the four conditions of `wfSentence` by `decide` over `Fin card` (`dWF`), and
  returns `none` if they fail.
* Otherwise it computes, for each element `e`: the rank of each position (`dRank`, a count);
  the relation symbol as `∑ 2^rank(y)` over the positions `y` with `relBit(e, y)` (`dCode`); the
  arity as the number of positions where `e` has an argument (`dArity`); and for each
  `k < arity` the term at the position of rank `k` (`dPosOfRank`, a `List.find?`), with its kind
  read in the order above and its index computed by `dCode`.
* `φ_s` (resp. `φ_b`) lists the atoms of the elements marked `atomS` (resp. `atomB`), in the
  order of the elements.

`sound`: on a well-formed presentation, the decoded instance is read by the structure
(`reads_dec`), so `problem` agrees with `Problem.IsYes` on it. `total`: a structure satisfying
`wfSentence` passes `dWF`. Encoding then decoding gives back the original instance exactly,
because the elements follow the order of the lists.

## Faithfulness (`Spec.faithful`)

For every instance `i`, the encoded structure satisfies `wfSentence` and reads as `i`
(`reads_enc`: atom occurrence `k` of `φ_s` reads as `φ_s[k]`, and `AtomIs` is functional). So
`Problem.IsYes i ↔ (wellFormed ⊓ problem) (encoding.Univ i)`.

## Other choices

* The vocabulary is declared inside `namespace Spec` with `fo_language`, which makes `Spec.L`
  `protected`, so the file always writes it as `Spec.L`.
* Positions start at rank 0, and the bit at rank `b` has weight `2^b` (least significant bit
  first), matching `Nat.testBit`.
* ♂ and ♀ have no elements and no index; they are argument kinds only, as in `Problem.Term`.
* The empty instance (both queries empty) encodes to the empty structure. It is a no-instance on
  both sides, since the empty CQ has value 1 and `2 ≤ 1` fails.
