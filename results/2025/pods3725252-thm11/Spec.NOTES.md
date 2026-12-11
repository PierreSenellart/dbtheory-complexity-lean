# Notes on Spec.lean

`Spec.lean` states Theorem 1.1 of the paper (Another MCS is NP-complete, even
for instances where |Z| = O(n)) in the DescriptiveComplexity library, for the
problem `Problem.IsYes` of `Problem.lean`:

    def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is neither proved nor assumed. Everything else (the size
equality, faithfulness, the decoding) is proved in full.

## Declarations

| Lean | Role |
|---|---|
| `FirstOrder.Language.anotherMcs`, `Spec.L` | the vocabulary (declared with `fo_language`, prefix `am`) |
| `Spec.IsSStr`, …, `Spec.IsOne` | the relations read off a structure |
| `Spec.posRank`, `Spec.digitRank` | ranks of positions and digits |
| `Spec.Encodes`, `Spec.Spells`, `Spec.Represents` | numbers at positions, words of string elements, instance represented by a structure |
| `Spec.Holds`, `Spec.problem` | the problem on structures |
| `Spec.Elt`, `Spec.encRel`, `Spec.encoding` | the universe and the encoder |
| `Spec.card_elt`, `Spec.encoding_size` | the universe has exactly `Problem.size I` elements; `encoding.size = Problem.size` |
| `Spec.wfStrKinds`, …, `Spec.wfDigitValues`, `Spec.wfSentence`, `Spec.wellFormed` | well-formedness |
| `Spec.faithful` | `IsYes I ↔ (wellFormed ⊓ problem) (encoding of I)` |
| `Spec.decode`, `Spec.decoding` | the computable decoder |
| `Spec.exampleInstance`, `Spec.examplePres` | a worked example, checked by `#guard` |

## Vocabulary

Seven relation symbols:

| symbol | arity | meaning |
|---|---|---|
| `sStr s` | 1 | `s` is a string of S |
| `zStr s` | 1 | `s` is a string of Z |
| `pos s p` | 2 | `p` is a position (symbol occurrence) of the string `s` |
| `posLt p q` | 2 | position `p` comes before position `q` |
| `digit p b` | 2 | `b` is a binary digit of the symbol written at position `p` |
| `digitLt b c` | 2 | digit `b` is less significant than digit `c` |
| `one b` | 1 | digit `b` is 1 (an unmarked digit is 0) |

## The encoding

For an instance `I = (S, Z)` the universe is
`Elt I = Unit ⊕ StrElt I ⊕ PosElt I ⊕ DigElt I`:

* `Unit`: one *instance element*, which carries no relation;
* `StrElt I = {w // w ∈ S} ⊕ {w // w ∈ Z}`: one string element per string of
  S (marked `sStr`) and one per string of Z (marked `zStr`);
* `PosElt I = Σ t : StrElt I, Fin t.word.length`: one position element per
  symbol occurrence; `pos` links it to its string, and `posLt` orders the
  positions of each string by index;
* `DigElt I = Σ p : PosElt I, Fin (Nat.size p.sym)`: the symbol `a` written at
  position `p` in binary, one digit element per binary digit of `a`
  (`Nat.size a` of them, none for `a = 0`, no leading zero); `digit` links it
  to its position, `digitLt` orders the digits of a position from least to
  most significant, and `one` marks the digits equal to 1.

The encoder `encRel` is a plain computable `def` (a `match` on the summands with
`decide` on equalities of indices and `Nat.testBit`).

### Size

`Problem.size I = 1 + Σ_{w ∈ S} strSize w + Σ_{w ∈ Z} strSize w` with
`strSize w = 1 + Σ_{a ∈ w} (1 + Nat.size a)`. The universe has one element per
unit of this sum: the instance element for the leading 1, a string element for
the 1 of each `strSize`, a position element for the 1 of each symbol, and
`Nat.size a` digit elements for the binary length of each symbol. So
`Fintype.card (Elt I) = Problem.size I` exactly (`card_elt`), and both
polynomial bounds of `Encoding` (`card_le`, `le_card`) hold with constant 1 and
degree 1.

### Choices

1. **Symbols are written in binary, not in unary.** The task asks for unary
   encodings of numbers wherever the size bounds allow it. The only numbers in
   an instance are the symbols, and `Problem.size` counts each one by its
   binary length. A unary symbol `a` would need about `a` elements, which can
   be exponential in the size (the one-symbol string `[2^k]` has size `k + 4`),
   so `card_le` fails. Capping does not apply either: replacing symbols by
   `min(a, bound)` would identify distinct symbols and change the answer.
   Encoding only the identity of symbols (an equality relation between
   positions, or one element per distinct symbol) breaks `le_card`, because the
   size then grows with the bit length of the symbols while the universe does
   not (again `[2^k]`). So each symbol is written in binary, one digit element
   per bit. The problem does not depend on the numeric value of the symbols,
   only on equality between them; on the structure, two positions carry the
   same symbol iff their digit sequences are equal.
2. **Binary digits per occurrence, not per distinct symbol.** `Problem.size`
   counts the bit length at every occurrence, so the digits are attached to
   each position. This makes the universe size equal `Problem.size`.
3. **No leading zero.** A symbol `a` has exactly `Nat.size a` digits, the most
   significant one being 1, so every number has a unique representation
   (`0` has no digit at all). The well-formedness condition requires this.
4. **Strings of S and of Z are separate elements.** A word in both S and Z gets
   one `sStr` element and one `zStr` element; `sStr` and `zStr` are
   exclusive.
5. **Order relations rather than successor relations.** `posLt` and `digitLt`
   are strict total orders (per string, per position). The index of a position
   (resp. digit) is its *rank*, the number of positions of the same string
   (resp. digits of the same position) below it.
6. **The instance element.** It accounts for the leading `1` of
   `Problem.size` and makes every encoded universe nonempty, even for
   S = Z = ∅. Well-formedness requires exactly one such element.

## The problem on structures

On an arbitrary `L`-structure `A`:

* `posRank s p = |{q | pos s q ∧ posLt q p}|` and
  `digitRank p b = |{c | digit p c ∧ digitLt c b}|` (`Set.ncard`);
* `Encodes p v`: the digit ranks of `p` are exactly `0, …, Nat.size v - 1`,
  and the digit of rank `j` is marked `one` iff `v.testBit j`;
* `Spells s w`: the position ranks of `s` are exactly `0, …, |w| - 1`, and the
  position of rank `i` encodes `w[i]`;
* `Represents A I`: `I.S` (resp. `I.Z`) is the set of words spelled by the
  `sStr` (resp. `zStr`) elements;
* `problem A` (`Holds A`): there is an instance `I` with `Represents A I` and
  `Problem.IsYes I`.

A structure represents at most one instance (`Represents.unique`, from
`Spells.unique` and `Encodes.unique`). The problem is therefore exactly
`Problem.IsYes` of the instance the structure represents, including the promise
that every string of Z is an MCS of S and the restriction `|Z| ≤ c · n`, which
are part of `Problem.IsYes`. Isomorphism invariance is proved by transporting
ranks and relations along the isomorphism.

On a structure that is not well-formed, string elements spelling no word are
ignored. This convention only matters outside `wellFormed`, and the statement
is about `wellFormed ⊓ problem`.

## Well-formedness

`wfSentence` is the conjunction of nine first-order sentences, written with
the library's `fo%` syntax:

* `wfStrKinds`: no element is both `sStr` and `zStr`;
* `wfPosOwner`: `pos s p` implies that `s` is a string and `p` is not;
* `wfPosUnique`: every position has a single string;
* `wfDigitOwner`: `digit p b` implies that `p` is a position and that `b` is
  neither a string nor a position;
* `wfDigitUnique`: every digit has a single position;
* `wfInstanceElt`: exactly one element is neither a string, a position, nor a
  digit;
* `wfPosOrder`: `posLt` relates only positions of the same string, is
  irreflexive and transitive, and is total on the positions of each string;
* `wfDigitOrder`: the same for `digitLt` and the digits of each position;
* `wfDigitValues`: only digits are marked `one`, and the most significant digit
  of each position is marked `one`.

Every encoded structure satisfies `wfSentence` (proved, as part of
`faithful`). Conversely, a finite structure satisfying it is, up to
isomorphism, the encoding of an instance, except for one thing: two string
elements of the same kind may spell the same word. Excluding such duplicates
would require comparing two strings of unbounded length, which is not
first-order. Duplicates are harmless: S and Z are read as *sets* of spelled
words, so a duplicated string counts once, including in `|Z|`.

## The decoding

`decode : FinPresentation L → Option Instance` is computable and always
returns `some`. On a presentation it computes:

* the ranks, as `Finset` cardinalities (`dPosRank`, `dDigitRank`);
* the number written at a position (`dValue`), read off its digits directly:
  with `k` the number of digits of the position (`dNumDigits`), bit `j < k`
  of the value (`dBit`) is set iff some digit of the position of rank `j` is
  marked `one`, and `dValue` is the number with these bits
  (`Nat.ofBits` of Batteries, little-endian). No search over candidate
  values is made. If the position encodes some `v` (`Encodes`), then
  `Nat.size v ≤ k`, the bits read are those of `v`, and `dValue = v`
  (`dValue_eq`);
* a candidate word for each string element (`dWord`): its length is the number
  of distinct position ranks, and its `i`-th symbol is the value of the first
  position of rank `i`;
* S (resp. Z) as the set of candidate words of the `sStr` (resp. `zStr`)
  elements that do spell their candidate word (a decidable check, `dSpells`).

If an element spells some word, that word is its candidate word, so the
decoded instance is exactly the one the structure represents
(`represents_decode`). Soundness (`Decoding.sound`) follows from uniqueness of
the represented instance. Totality is immediate. The decoder needs no
well-formedness and is defined on all presented structures. The worked example
`examplePres` (S = {[2], [1, 2]}, Z = {[2]}) is decoded back to
`exampleInstance` by a `#guard`.

Every step of the decoder is polynomial in the number of elements of the
structure: ranks are cardinalities of filtered `Finset`s over the universe,
`dValue` makes `k` steps for a position with `k` digits, `dWord` is a list of
length a cardinality, and `dSpells` and `dBit` are bounded quantifications
over the universe. The encoder is a `match` on the summands of the universe
with equality tests and `Nat.testBit`. The linter of `scripts/CodingLint.lean`
flags nothing on either side; no budgeted recursion (`Coding.Budget`) and no
size certificate (`Spec.Bound`) is needed.

## Changes from the previous (rejected) statement

The previous statement was rejected by the linter for a single reason: its
`dValue` searched for the value of a position among all `v < 2^k`
(`List.range (2 ^ k)`, `k` the number of digits), an exponential iteration.
`dValue` now builds the value from its bits (`Nat.ofBits` of the bits
`dBit S p j`, `j < dNumDigits S p`), and the proof `dValue_eq` was rewritten
accordingly. Nothing else changed: the vocabulary `L`, the problem
`problem`, the well-formedness sentence `wfSentence`, the encoding and its
proofs (`encoding_size`, `faithful`), and the rest of the decoder (and its
specification: it returns the unique instance the structure represents) are
those of the previous statement.

## Universe of the statement

`MainStatement` is NP-completeness (the library's `NP.Complete`: membership in
the ∃SO-definable class and hardness under first-order reductions) of
`wellFormed ⊓ problem`, which is Another MCS with |Z| ≤ c · n, c =
`zBoundConst` = 1, on the well-formed structures. Through `faithful` and
`decoding` this is the problem `Problem.IsYes` on concrete instances, with
sizes measured by `Problem.size`.
