# Notes on `Spec.lean`

`Spec.lean` states Corollary 4.7(1), second sentence, of ten Cate, Kolaitis, Lutz,
*Query Repairs*: "For inputs consisting of a bounded number of examples,
⪯^cod-generalization-existence is coNP-complete". The problems are those of
`Problem.lean`, one for each bound `q : Problem.Param` on `|E⁺| + |E⁻|`.
`MainStatement` is the definition required by the task: `wellFormed q ⊓ problem q` is
in coNP for every `q`, and it is coNP-hard for some `q`. It is stated, not proved.
Everything else (size bounds, faithfulness, decoding) is proved without `sorry`.

## The encoding in one paragraph

An input `(q, E)` is written as a **word** over a 10-letter alphabet (`Letter`). Its
relation symbols, variables and values are written in **binary**. The word is then
turned into a finite structure in the usual way for words: the universe is the set of
positions, a binary relation `lt` orders the positions, and there is one unary
predicate per letter. The length of the word of an input is **exactly**
`Problem.size` of the input (`length_ser`), so the universe has exactly
`Problem.size i` elements. On a finite structure `A`, the problem reads the word of
`A` along `lt` (`word A`), parses it into an input (`parse`), and evaluates
`Problem.IsYes q` on that input.

## Vocabulary (`L q`)

`L q` is the same vocabulary `lang` for every `q`. The fixed part only enters through
`Problem.IsYes q`. `lang` is relational:

* `Rel.lt` (binary): the order of positions;
* `Rel.letter c` (unary), one for each `c : Letter`: position `x` carries letter `c`.

## The alphabet and the word of an input (`ser`)

| Letter | Meaning |
|---|---|
| `d0`, `d1` | binary digit of a tuple entry (a variable of the query, or a value of an example) |
| `s0`, `s1` | binary digit of a relation symbol |
| `sep` | end of a tuple entry |
| `close` | end of a tuple |
| `qend` | end of the body of the query |
| `pend` | end of the database of a **positive** example |
| `nend` | end of the database of a **negative** example |
| `stop` | end of the input |

The grammar of `ser i` is:

```
input   ::= tuple(head) fact(α₁) … fact(αₙ) qend example⁺… example⁻… stop
tuple   ::= (entry sep)* close           -- entry: digits d0/d1
fact    ::= symbol tuple                 -- symbol: digits s0/s1
example⁺ ::= fact* pend tuple
example⁻ ::= fact* nend tuple
```

Choices:

1. **Numbers in binary, least significant digit first** (`numDigits`). A positive
   number is written with its `Nat.bits`, and `0` as the single digit `0`. So a number
   takes exactly `Problem.bits n = max 1 (Nat.size n)` letters.
2. **Why not unary.** Every number of an input is an identifier: a relation symbol, a
   variable or a value. `Problem.size` counts identifiers in binary. A unary encoding
   would give a universe exponential in the size (`card_le` fails). The capping that the
   task allows does not apply either. Two distinct identifiers must stay distinct, so
   replacing an identifier by its minimum with a bound can change the answer.
   Renaming identifiers to small numbers would keep the answer, but then the universe
   would no longer bound the size (`le_card` fails: one fact `R(2^m)` has size about
   `m`). So identifiers are written in binary. Arity, tuple lengths and the number of
   atoms, facts and examples are not written as numbers. They come from the
   positional structure of the word (one entry per tuple component, one block per atom,
   fact or example).
3. **Separate digit letters for symbols and entries.** A fact is written as its
   symbol's digits followed directly by its tuple. Using `s0`/`s1` for the symbol and
   `d0`/`d1` for entries makes the boundary visible without a delimiter, so the length
   matches `Problem.factSize = bits f.1 + tupleSize f.2` exactly.
4. **Delimiters mirror `Problem.size`.** One `sep` per tuple entry and one `close` per
   tuple (`tupleSize`). One end letter per database (`pend`/`nend`, the `+1` of
   `dbSize`). One `qend` (the `+1` of `cqSize`). One `stop` (the `+1` of `size`). With
   these, `(ser i).length = Problem.size i` is an equality.
5. **Polarity of examples.** Positive and negative examples are told apart by the letter
   that ends their database (`pend` or `nend`), not by a separator between `E⁺` and
   `E⁻`. `Problem.size` has no room for such a separator.
6. **The body of the query is a list.** Its atoms are written in order, with
   repetitions, as in `Problem.CQ.body`. `Problem.cqSize` counts every list entry, so
   collapsing repetitions would break `le_card`.
7. **Finite sets** (the facts of a database, `E⁺`, `E⁻`) are written once per element,
   in the lexicographic order of the words of their elements (`serSet`, `Letter`
   ordered by index). This is the computable way to list a `Finset` with no order on
   its elements, and each element is written exactly once, as `Finset.sum` in
   `Problem.size` counts it.

The encoding (`encoding q`) has universe `Fin (ser i).length`. `lt` is the order of
`Fin`, and `letter c` holds at position `x` when the `x`-th letter of `ser i` is `c`
(`encRel`, a computable `Bool`-valued function). The declared size is `Problem.size`
(`encoding_size` is `rfl`). Both bounds `card_le` and `le_card` hold with constant `1`
and degree `1`, because `Nat.card` of the universe equals `Problem.size i`.

## Parsing (`step`, `parse`)

`parse` is a left fold of a finite-state reader `step` with accumulators (`St`). It is
total: every word is read as some input. On words `ser i`, it gives back `i` exactly
(`parse_ser`). On other words the junk conventions are those of `step`:

* digits are appended to the current entry or symbol, whatever the phase; extra
  leading digits are allowed (e.g. `0 0` reads as `0`);
* `sep` ends an entry, and an empty entry reads as `0`;
* `close` ends a tuple. In phase `head` it is the head, and the phase becomes `body`.
  In phases `body`/`db` it is an atom or fact with the symbol read so far. In phases
  `tupP`/`tupN` it is an example, whose database is the **set** of facts read since the
  previous example (or since `qend`);
* `qend` makes the facts read so far the body of the query; `pend`/`nend` start the
  tuple of an example; `stop` is ignored; whatever is unfinished at the end is dropped;
* facts of a database and examples are collected into `Finset`s, so repeated or
  unsorted blocks are allowed and read as the set they list.

## The problem on structures (`word`, `problem`)

For a finite structure `A`, `word A` (via `wordOf`) has length `|A|`. Its `k`-th letter
is the first letter, in the order `d0, d1, s0, …, stop`, carried by an element of
**rank** `k`, where the rank of `x` is the number of `y` with `lt y x`. If no such
letter exists, the `k`-th letter is `stop`. These conventions only matter on structures
that are not well-formed. On a well-formed structure (strict linear order, one letter
per element), ranks are `0, …, |A|-1` and `word A` is the word the structure spells.
For an infinite structure, `word A` is the empty word. `problem q` holds on `A` when
`Problem.IsYes q (parse (word A))`. It is isomorphism-invariant because `word` is
(`word_iso`): ranks and letters move along isomorphisms.

## Well-formedness (`wfSentence`)

`wfSentence q` says that `lt` is a strict linear order (irreflexive, transitive, total)
and that each element carries exactly one letter (`realize_wfSentence`). These are
exactly the structures that are words over `Letter`, and every such word is read as an
input by the total parser `parse`. The encoding satisfies it (`wellFormed_encoding`).

Why no stronger condition: the image of `ser` is not first-order definable over
words. Listing a finite set means each element appears once and in strictly increasing
lexicographic order. Already the words encoding a database with two facts of the same
symbol form a non-regular language, because the two tuples must differ. A language
definable in FO over `<` is regular, so this language is not FO-definable. So some
words that are not encodings must be read by convention anyway. The convention chosen,
the total parser above, makes every word a representation of an input, and the decoder
needs no further condition. Grammatical conditions (e.g. "`qend` occurs once") are
therefore not included in `wfSentence`. On a word that breaks them, the parser's
conventions apply.

## Faithfulness (`faithful`)

For every input `i`: `Problem.IsYes q i ↔ wellFormed q (enc i) ∧ problem q (enc i)`.
This follows from `word_encoding` (the word of `enc i` is `ser i`), `parse_ser`, and
`wellFormed_encoding`.

## Decoding (`decoding`)

`decode S` reads the word of a presented structure `S` with the computable `wordOf`
(ranks computed as `Finset` cardinalities on `Fin S.card`) and parses it. `dec S`
always returns `some (decode S)`. Soundness holds because `word (Fin S.card)` equals
that computed word (`word_presentation`), and totality is immediate. The decoder
returns an input for every presentation, well-formed or not.

## Computability

`encoding.relBool` (through `encRel` and `ser`, which sorts with `Finset.sort`) and
`decoding.dec` (through `decode`, `wordOf` and `parse`) are plain computable
definitions. Both were run on a small instance: the encoder produces a word of length
`Problem.size`, and the decoder applied to the presented encoding, and to an isomorphic
copy with reversed positions, returns the original instance.
