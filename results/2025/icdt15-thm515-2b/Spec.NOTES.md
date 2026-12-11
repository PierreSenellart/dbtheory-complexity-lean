# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15(2), second sentence, of the ICDT 2025 paper (Theorem 5.17(2)
of the full version) with the DescriptiveComplexity library: for inputs with a bounded number
of examples, ⪯^edit-dist-repair-existence is coNP-complete. The concrete problem is the one of
`Problem.lean` (`Problem.IsYes b`, with `b : Problem.Param` the bound on the number of
examples); `Spec.lean` adds its encoding by finite structures, the problem on structures, the
well-formedness condition, a faithfulness proof and a decoder, and the statement
`MainStatement`, which is neither proved nor assumed.

## Declarations

| Lean | Role |
|---|---|
| `Sym` | the alphabet of the words encoding instances (7 letters) |
| `Tok`, `Tok.syms` | tokens of an instance and their letters |
| `bitsOf`, `bitSym` | binary digits of a number and their letters |
| `atomToks`, `exampleToks`, `instanceToks`, `serialize` | the encoder at the level of words |
| `tokenize`, `ParseState`, `tokStep`, `parseToks`, `parse` | the parser of words |
| `parse_serialize` | `parse (serialize x) = x` |
| `length_serialize` | `(serialize x).length = Problem.size x` |
| `Rel`, `Lang`, `L b` | the vocabulary |
| `wordRelBool`, `wordPres` | the word structure of a word, as a `FinPresentation` |
| `word_eq_of_equiv` | isomorphic word structures come from the same word |
| `problem b` | the problem on finite structures |
| `wordSentence`, `wfSentence b`, `wellFormed b` | well-formedness |
| `encoding b`, `encoding_size`, `faithful` | the bundled encoding and its faithfulness |
| `rank`, `letterAt`, `elemOfRank`, `readWord`, `IsWordPres`, `decode` | the decoder |
| `decoding b` | the bundled decoding |
| `MainStatement` | the result, as the paper claims it |

## The vocabulary

`L b` is the same vocabulary `Lang` for every bound `b`: a binary relation `lt` and, for each
letter `c : Sym`, a unary relation `letter c`. These are the word structures over `Sym`: the
universe is the set of positions of a word, `lt` is the order of positions, and `letter c`
marks the positions that carry `c`. Relation symbols are the inductive family `Rel`
(`lt : Rel 2`, `letter c : Rel 1`), with the abbreviations `ltRel` and `letterRel c` at type
`Lang.Relations _`.

## The encoding

An instance `x` is encoded by the word structure of the word `serialize x`, whose universe is
`Fin (serialize x).length`.

### Letters

`Sym` has seven letters: the binary digits `zero` and `one`; the terminators `endNum` (ends a
number that is an entry of a list: an answer variable, an argument of an atom, an entry of an
example tuple) and `endRel` (ends the relation symbol of an atom); and the markers `query`,
`pos`, `neg`, which open the query, a positive example and a negative example.

### Tokens and words

The word of an instance is built from tokens (`Tok`):

* the query: `query`, then one `num` token per answer variable, then each body atom in the
  order of the list `body`;
* an atom `R(u₁,…,uₙ)`: `rel R`, then `num u₁ … num uₙ`;
* then each positive example, then each negative example: the marker `pos` (resp. `neg`),
  one `num` token per entry of the tuple, then each fact as an atom.

A token is written as letters by `Tok.syms`: `num n` is the binary digits of `n` followed by
`endNum`, `rel r` the binary digits of `r` followed by `endRel`, and a marker is the
corresponding single letter.

### Numbers: binary, not unary

The only numbers of an instance are identifiers: variables of the query, values of the
examples, and relation symbols. `Problem.size` measures each by the length of its binary
representation (`numBits`). A unary encoding (a marked set of `n` elements for the
identifier `n`) would make the universe exponential in the size of the instance, violating
the `card_le` bound of `Encoding`, and capping an identifier changes the answer (it can merge
two distinct identifiers), so the cap-then-unary option does not apply either. Numbers are
therefore written in binary, least significant digit first (Mathlib's `Nat.bits`), with `0`
written as the single digit `zero` (`bitsOf`), so that a number takes exactly `numBits n`
digits. The bound `b` is the fixed part of the input and is not encoded.

### Finite sets

The facts of an example and the sets `E⁺` and `E⁻` are `Finset`s. The encoder lists them in
increasing order for two fixed computable linear orders, declared as instances in `Spec`:
atoms are compared lexicographically by the list `rel :: args`, data examples by the key
`tuple :: (sorted facts, each as rel :: args)` (`DataExample.key`, proved injective). The
body of the query is a `List` and is written in its own order, repetitions included, as
`Problem.size` counts it.

### Size

Every letter accounts for exactly one unit of `Problem.size`: a list entry is `numBits n`
digits plus its terminator (`listSize`), an atom is its relation symbol's digits plus
`endRel` plus its arguments (`atomSize`), the query and each example have one marker letter
(the `1 +` of `cqSize` and `exampleSize`). Hence `(serialize x).length = Problem.size x`
(`length_serialize`), and the universe of the encoded structure has exactly
`Problem.size x` elements. Both bounds of `Encoding` (`card_le` and `le_card`) hold with
`c = d = 1`. `encoding_size` is `rfl`: the declared size is `Problem.size`.

### Computability

`encoding.relBool` is `wordRelBool (serialize x)`, a plain computable definition: sorting
uses `Finset.sort`, numbers `Nat.bits`. The `#guard`s at the end of `Spec.lean` run the
encoder and the decoder when the file is built: on `sampleInstance`, the word has
`Problem.size` letters, and decoding its word structure gives the instance back, also when
the structure is presented with its positions in reverse order (`reversedPres`). A
presentation whose `lt` is not an order (`nonWordPres`) decodes to `none`.

## The problem on structures

`parse : List Sym → Problem.Instance` reads a word from right to left, first into tokens
(`tokenize`), then into an instance (`parseToks`). It is total: every word describes an
instance. In particular:

* digits are read into the number whose terminator follows them; digits that do not precede
  a terminator (through digits only) are ignored, and leading zero digits do not change a
  number;
* a `rel` token makes an atom of the `num` tokens that follow it up to the next `rel` token or
  marker; a marker `pos`/`neg` makes an example of the `num` tokens and atoms that follow it
  up to the next marker; the marker `query` makes the query in the same way (the leftmost
  `query` marker of the word gives the query; a word without one has the query with no
  answer variable and no atom);
* the listed facts and examples are collected into `Finset`s, so their order and repetitions
  are immaterial.

`parse (serialize x) = x` (`parse_serialize`).

`problem b` holds on a structure `A` iff there is a word `w` such that `A` is isomorphic to
the word structure of `w` and `Problem.IsYes b (parse w)`. It is isomorphism-invariant by
composition of isomorphisms. Since isomorphic word structures come from the same word
(`word_eq_of_equiv`: an isomorphism preserves `lt`, hence is the identity on positions, and
preserves letters), on the word structure of `w` the problem is exactly
`Problem.IsYes b (parse w)` (`problem_wordPres_iff`). Thus the problem accepts every word
describing a yes-instance, whatever the order in which the sets are listed, with or without
repeated facts or examples and leading zero digits; it is not restricted to the words
`serialize x`.

The semantics of `Problem.IsYes` (cores, edit distance, repairs) is not re-expressed on
structures: the problem on structures reads an instance off the word and applies
`Problem.IsYes` to it.

## Well-formedness

`wfSentence b` (= `wordSentence`, the same for every `b`) is the first-order sentence

* `lt` is irreflexive, transitive and total (`lt(x,y) ∨ x = y ∨ lt(y,x)`), i.e. a strict
  linear order; and
* every element carries at least one letter (`⋁ c, letter c (x)`) and at most one
  (`letter c (x) ∧ letter d (x) → c = d` for all letters `c ≠ d`).

The finite structures satisfying it are exactly the structures isomorphic to word
structures, and each of them represents the instance described by its word. Every encoded
instance is well formed (`wordPres_wellFormed`). No further condition on the shape of the
word is imposed, since every word describes an instance.

## Faithfulness

`faithful b : (encoding b).Faithful (Problem.IsYes b) (wellFormed b ⊓ problem b)`: the encoded
structure of `x` is (definitionally) the word structure of `serialize x` (`encodingEquiv`),
which is well formed and on which the problem is `IsYes b (parse (serialize x))`, that is
`IsYes b x`.

## The decoder

`decode` takes a presented structure `S` (`FinPresentation`) and

* ranks each element by the number of elements below it for `lt` (`rank`);
* takes as letter of an element the first letter of `Sym.all` it carries (`letterAt`);
* checks (`IsWordPres`, decidable) that `lt i j` holds iff `rank i < rank j`, that ranks are
  below the cardinality and injective, and that each element carries exactly its letter
  `letterAt`;
* if so returns `some (parse (readWord S))`, where `readWord S` lists the letters of the
  elements by increasing rank; otherwise `none`.

When the check passes, ranking is an isomorphism from `S` onto the word structure of
`readWord S` (`wordEquiv`), hence `decode_sound`. Every well-formed presentation passes the
check (`isWordPres_of_wellFormed`), hence totality. `decoding b` bundles `decode` with these
two facts; the decoder is a plain computable definition.

## The statement

`MainStatement` is exactly the definition required by the task: membership of
`wellFormed b ⊓ problem b` in the library's `coNP` (`PiP 1`, universal second-order
definability) for every bound `b`, and `coNP`-hardness (cofinal hardness under the library's
first-order reductions) for some bound `b`.

## Other choices

* `L` is an `abbrev` for `Lang`, so that presented structures and word structures over `Lang`
  are structures over `L b` without conversion.
* `Spec.lean` imports `DescriptiveComplexity.Decoding`, `DescriptiveComplexity.Hierarchy`
  (for `coNP`) and `DescriptiveComplexity.Syntax` (for the `fo%` notation of `wordSentence`).
* The `LinearOrder` instances on `Problem.Atom` and `Problem.DataExample` are declared in
  `Spec.lean` (they are only used to list finite sets in the encoder); `Problem.lean` is
  unchanged.
