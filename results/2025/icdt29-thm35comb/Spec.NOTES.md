# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.5 of the paper for combined complexity: model checking for linear
FC-Datalog, with the program `P` and the word `w` both part of the input, is
PSPACE-complete. The statement is `MainStatement`, i.e.
`PSPACE.Complete (Spec.wellFormed ⊓ Spec.problem)`. The concrete problem is the one of
`Problem.lean` (`Problem.Instance`, `Problem.size`, `Problem.IsYes`). `MainStatement` is
stated and not proved. Everything else is proved: the size bounds of the encoding,
`faithful`, and the soundness and totality fields of `decoding`.

## Overview: instances as word structures

An instance `(P, w)` is written as a string of *tokens* (`Spec.serialize`). The string is
presented as an ordered *word structure*, which is the classical way of giving a string to a
logic.

* **Universe**: the positions of the token string.
* **Vocabulary `Spec.L`** (relational, built by hand like the library's `fo_language`
  vocabularies: an inductive `Spec.Rel` of symbols indexed by arity, `Empty` function
  symbols, an `IsRelational` instance):
  * `lt` (binary): the strict linear order of the positions;
  * `kind κ` (unary), one symbol for each of the 24 token kinds `κ : Spec.Kind`: the
    position carries a token of kind `κ`;
  * `one` (unary): the position carries a binary digit equal to `1`.

A token is a pair `(κ, b)` of a kind and a bit. The bit is `true` only on binary digits
equal to 1.

## The token grammar

Each number of the instance is written as a *marker* token, which says what the number is,
followed by its digits. There are 12 marker kinds, each with its own digit kind, for 24
kinds in all:

| marker | digits | what it introduces |
|---|---|---|
| `univ` | `univBit` | the universe variable `u` (binary) |
| `ans` | `ansBit` | the output symbol `Ans` (binary) |
| `decl` | `declBit` | a declared relation symbol `R` of `relations` (binary) |
| `arity` | `arityTick` | the arity of the preceding declared symbol (**unary**, capped) |
| `rule` | `ruleBit` | a rule, and its head relation symbol (binary) |
| `head` | `headBit` | a head argument (variable, binary) |
| `eqAtom` | `eqBit` | a pattern equation `x ≐ α`, and its variable `x` (binary) |
| `term` | `termBit` | a terminal symbol of the pattern `α` (binary) |
| `var` | `varBit` | a variable symbol of the pattern `α` (binary) |
| `relAtom` | `relBit` | a relation atom `R(y⃗)`, and its symbol `R` (binary) |
| `arg` | `argBit` | an argument `yᵢ` of a relation atom (variable, binary) |
| `letter` | `letterBit` | a letter of the word `w` (terminal, binary) |

The serialization follows the grammar

    univ univBit* ans ansBit* (decl declBit* arity arityTick*)*
      (rule ruleBit* (head headBit*)*
        (eqAtom eqBit* (term termBit* | var varBit*)* | relAtom relBit* (arg argBit*)*)*)*
      (letter letterBit*)*

Every list of the instance is written in its order, with its repetitions:
* the declarations `relations`;
* the rules;
* the head arguments of a rule;
* the body atoms of a rule, in their order;
* the symbols of a pattern;
* the arguments of a relation atom;
* the letters of `w`.

Repetitions and positions matter for `Problem.IsYes`: a repeated relation symbol in
`relations` violates `Nodup`, and linearity counts positions in a body. For this reason
nothing is turned into a set.

Implementation: `serialize I = flatChunks (topChunks I)`. A *chunk* `(κ, body)` stands for
the tokens `(κ, false) :: body`, and the nested chunks of rules, atoms and declarations are
flattened in place.

## Numbers

### Names are written in binary

The universe variable, `Ans`, relation symbols, variables, terminals, and the letters of `w`
are all *names*. The semantics only compares them for equality.

* Each name `n` is written in binary, least significant digit first, with exactly
  `Problem.numSize n = ⌊log₂ n⌋ + 1` digit tokens (`Spec.numToks`, `Spec.bitsOf`).
* Digit `i` is `Nat.testBit n i`, for `i` in `List.range (numSize n)`. The digits are
  computed position by position, with no recursion on `n`.
* A digit is `1` iff the position is marked `one`.
* Reading (`Spec.numVal`, `Spec.bitsVal`) accepts any number of digits, so leading zeros
  and an empty digit string (read as 0) are allowed in well-formed structures.

Why not unary: unary, as the size of a marked set, is ruled out. `Problem.size` counts a
name by its binary length, so a unary name would make the universe exponential in the size,
which breaks `card_le`.

Why not cap and then write in unary: capping does not work for names either. Replacing a name
`n` by `min n B` merges all names `≥ B`, and that changes the answer: two distinct variables
or terminals would become equal.

Binary is therefore the only option the size bounds leave for names. The digits are attached
to the position of each occurrence, and names are not shared elements of the universe. Two
occurrences denote the same name when they write the same number.

### Arities are written in unary, capped at `Problem.size I`

An arity `k` of a declared symbol is the only number the semantics uses as a quantity: it is
compared with the length of argument lists in `Program.HasArity`. Unary is favoured, but `k`
itself may be exponential in the size of the instance.

* The encoder first replaces `k` by `min (Problem.size I) k`.
* It then writes `min (Problem.size I) k` `arityTick` tokens after the `arity` marker.
* The decoded arity is the number of ticks, i.e. the size of the marked set of tick
  positions of the declaration.

The bound `Problem.size I` is polynomial (indeed linear) in the size of the instance, and the
cap does not change the answer (`Spec.isYes_capArities`):
* every head-argument list and every relation-atom argument list of the instance is strictly
  shorter than `Problem.size I` (`headArgs_length_lt`, `relArgs_length_lt`);
* the arity `0` of `Ans` is below the cap;
* so `(R, k)` is declared with the length of such a list iff `(R, min (size I) k)` is;
* the cap does not touch the relation symbols, so the `Nodup` condition is unchanged;
* linearity and the semantics (`Derives`) do not read the arities.

Reading the encoded structure back gives exactly the capped instance:
`parse (serialize I) = capArities I` (`Spec.parse_serialize`).

### Size bounds

The length `|serialize I|` is at least `Problem.size I - 1` and at most
`3 (Problem.size I + 1)²`.

Lower bound, `size I ≤ |serialize I| + 1` (no compression), because each number contributes
at least its binary length in tokens:
* each pattern symbol is exactly `Sym.size` tokens, and each pattern equation exactly
  `Atom.size` tokens;
* a relation atom, a rule, or a declaration takes at least its share of the size.

Upper bound, `|serialize I| ≤ 3 (size I + 1)²` (no padding):
* each chunk except the arity ticks is at most twice its share of the size;
* the at most `size I` declarations each add at most `size I` ticks.

These give `card_le` with `(c, d) = (3, 2)` and `le_card` with `(c, d) = (1, 1)`, and
`encoding.size = Problem.size` holds by definition.

## `Spec.problem`

`problem` holds of a structure `A` when:

    ∃ l : List Token, Spells A l ∧ Problem.IsYes (parse l)

* `Spells A l`: `A` is the word structure of the token string `l`. Some bijection
  `Fin l.length ≃ A` maps the order of positions to `lt`, the kinds to the `kind κ`
  relations, and the bits to `one`.
* `Spec.parse l` reads an instance off `l`.

The definition is isomorphism-invariant by transport of `Spells`. At most one string is
spelled by a structure (`Spells.unique`), because two such bijections differ by an order
automorphism of `Fin n`. On a structure that is not a word structure, `problem` is false.

Choice: the problem is defined by reading the structure back into a `Problem.Instance` and
applying `Problem.IsYes`, rather than by restating the FC-Datalog semantics on structures.
This makes `problem` agree with `Problem.IsYes` by construction, with no second copy of the
semantics of `Derives`, linearity and well-formedness of programs.

### The reading `Spec.parse`

The reading is total and works by cutting at markers (`Spec.splitAtMarkers`):
* the top level is cut at `univ`, `ans`, `decl`, `rule`, `letter`;
* a rule at `head`, `eqAtom`, `relAtom`;
* a pattern equation at `term`, `var`;
* a relation atom at `arg`;
* a declaration at `arity`.

`univ` and `ans` are read from the first chunk of that kind, and `0` is used if there is
none. Chunks of a kind that is unexpected at a level are ignored. This leniency only matters
on strings outside the grammar, which `wellFormed` excludes. On strings of the grammar, the
reading is the one the grammar describes.

## `Spec.wfSentence` and `Spec.wellFormed`

`wfSentence` is a first-order sentence, the conjunction of six sentences written with the
library's `fo%` syntax:

1. `orderSentence`: `lt` is a strict linear order (irreflexive, transitive, total).
2. `kindSentence`: every position carries exactly one kind.
3. `oneSentence`: `one` holds only on binary-digit kinds (not on markers, not on arity
   ticks).
4. `firstSentence`: the first position carries `univ`.
5. `lastSentence`: the last position carries a kind that may end a string (`Kind.IsLast`):
   * any kind except `univ`, `univBit`, `decl`, `declBit`.
6. `nextSentence`: any two consecutive positions carry kinds `κ, κ'` with `Kind.Next κ κ'`:
   * a digit follows its own marker or a digit of the same number;
   * a marker `m'` follows a number introduced by a marker `m` when the grammar allows it
     (`Kind.MarkerNext`).

Every kind occurs exactly once in the grammar above (a linear regular expression). Its
language is therefore *local*: a nonempty string belongs to it iff its first kind, its last
kind, and all its pairs of consecutive kinds are allowed. The sentence says exactly this, so
the structures satisfying `wfSentence` are the word structures of strings generated by the
grammar, with `one` only on binary digits. These are the representations of instances, up to
the freedom of writing leading zeros in binary numbers.

The meaning of the sentence is `Spec.WellFormedWord` (`realize_wfSentence`). Every encoded
structure is well formed (`wellFormed_encoding`): the serialization satisfies the local
conditions of the grammar (`grammarOK_serialize`).

The empty structure satisfies `wfSentence` vacuously. It is not a yes-instance of `problem`,
because it spells the empty string, which reads as a program with no declaration, so `Ans` is
not declared. The decoder only has to handle nonempty structures.

Instances whose program is not a well-formed Boolean program, or is not linear, are still
encoded (and well formed as structures). They are no-instances of `problem`, as they are of
`Problem.IsYes`: the input restrictions are conjuncts of `IsYes` (see `Problem.NOTES.md`).

## Faithfulness

`Spec.faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`. For every
instance `I`:
* the encoded structure is well formed;
* it spells `serialize I` (`spells_encoding`), and only that string;
* that string reads as `capArities I`, which is a yes-instance iff `I` is.

## The encoder and the decoder

* **Encoder** (`Spec.encoding`, a plain computable `def`):
  * the universe of `I` is `Fin (serialize I).length`;
  * `relBool` is `Spec.wordRel (serialize I)`: `lt` is `<` on positions, `kind κ` compares
    the kind of the token, and `one` returns its bit.
* **Decoder** (`Spec.decode`, a plain computable `def`) works on a presentation `S`:
  1. It checks with `isWordB` that `lt` is a strict linear order and that every position
     carries exactly one kind. If not, it returns `none`.
  2. Otherwise it sorts the positions along `lt` (`List.mergeSort`) and reads the kind
     (`kindOf`) and the bit of each position into a token string (`tokensOf`).
  3. It returns `some (parse (tokensOf S))`.
* **Soundness**: a presented word structure spells `tokensOf S` (`spells_tokensOf`), and
  `problem` reads the same string, by uniqueness of the spelled string. So the decoded
  instance is decided by `Problem.IsYes` as the structure is decided by `problem`.
* **Totality**: a well-formed structure passes the `isWordB` check, so it always decodes.

On tests, decoding a presentation of an encoded instance gives `capArities I`, both for the
identity presentation and for a permuted one, and a structure without a linear order decodes
to `none`.

## Changes from the previous statement

The vocabulary `Spec.L`, the problem `Spec.problem`, the sentence `Spec.wfSentence` (so also
`Spec.wellFormed`), the token grammar, the reading `Spec.parse` and the decoder are the same
as in the previous statement. The token string that is produced is also unchanged, so the
encoded structure of every instance is the same. Only how two encoder definitions compute
it has changed. These are the places the lint flagged:

* `Spec.bitsOf k n` used to be a structural recursion on `k` that passed `n / 2` to the
  recursive call. The lint therefore required every name given to `Spec.numToks` to be a
  count, and names (variables, terminals, relation symbols, letters) are not counts.
  `bitsOf k n` is now `(List.range k).map (Nat.testBit n)`, which gives the same list of
  digits (`Spec.bitsOf_succ` restates the old recursion equation). `numToks` puts no
  requirement on `n` any more, because its bound `numSize n = Nat.log 2 n + 1` is a count.
  This also removes the flags on `argChunk`, `headChunk`, `letterChunk` and `ruleChunk`.
  Those were flagged only because they were partially applied in `List.map` and passed
  their parameter on to `numToks`.
* `Spec.declChunk cap p` writes `min cap p.2` ticks instead of `min p.2 cap`. Both are the
  same number. With `p.2` as the first argument, the lint required `p`, the declaration,
  to be fixed. With `cap` first, it requires only `cap` to be a count, and `cap` is
  `Problem.size I` at the call. `Spec.capArities`, `Spec.declLeaves` and the lemmas about
  them use the same argument order.

No `Spec.Bound` certificate and no `Coding.Budget` recursion was needed. The lint reports no
flag on either side; it accepts the two structural recursions of the decoder, `bitsVal` and
`splitAtMarkers`.

## Summary of the choices

1. A word-structure (string) encoding with a global linear order, rather than a relational
   encoding with an element per symbol. The instance is a nested, ordered syntax tree with
   repetitions, and a string keeps all of it. Well-formedness is then first-order, as a local
   language.
2. One digit kind per marker kind, so that the grammar is a linear regular expression and
   well-formedness is a conjunction of first/last/consecutive-pair conditions.
3. Names in binary, least significant digit first, with `numSize n` digits. Leading zeros
   are allowed on reading.
4. Arities in unary, capped at `Problem.size I`.
5. `problem` defined as "spells a token string whose reading is a yes-instance of
   `Problem.IsYes`".
6. A lenient, total reading `parse`, and a decoder that returns `none` exactly on presented
   structures that are not word structures.
