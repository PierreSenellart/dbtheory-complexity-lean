# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.1 of the paper ("Combined complexity of FC-Datalog is
EXP-complete") for the problem of `Problem.lean`. The input is a Boolean FC-Datalog program
and a word, and the question is whether the word is in the language of the program. The
statement is

```lean
def MainStatement : Prop := DescriptiveComplexity.EXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
```

It is not proved and not assumed. Everything else in the file is proved, with no `sorry` and
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Overview of the encoding

An instance is first **serialized** as a word over a finite alphabet `Sym` (`Spec.ser`). That
word is then presented as a finite structure, the **word structure** (`Spec.wordPres`):

* the elements are the positions of the word;
* the binary relation `lt` is the strict order `<` on positions;
* for each letter `c` of `Sym`, the unary relation `sym c` holds at the positions that carry
  `c`.

The vocabulary `Spec.L` has the symbol `lt` (arity 2) and one unary symbol `sym c` per letter
(45 of them), and no function symbols. The order is part of the vocabulary because a word is
an ordered object: the positions of the program and of the input word, and the digits of
each number, are only meaningful in order.

## The alphabet and the serialization

### Tokens

An instance is written as a sequence of **tokens** (`Spec.toks`). A token is either a number
together with its **kind** (its role in the instance), or a **tally** (one unit of an arity).
There are 11 kinds (`Spec.Kind`):

| kind | number it carries |
|---|---|
| `univ` | the universe variable `u` |
| `rel` | the name of a relation symbol declared in `R` |
| `ans` | the output symbol `Ans` |
| `head` | the head relation symbol of a rule |
| `harg` | a head argument of a rule |
| `eqv` | the left-hand variable `x` of a pattern equation `x ≐ α` |
| `pterm` | a terminal symbol in a pattern |
| `pvar` | a variable in a pattern |
| `rsym` | the relation symbol of a relation atom |
| `rarg` | an argument of a relation atom |
| `letter` | a letter of the input word |

The tokens come in this order:

```
u  (R k)*  Ans  ( H x* ( (x ≐ α) | (R y*) )* )*  w*
```

1. The universe variable `u`.
2. Each declaration `(R, k)` of `R`, in list order. The declaration is the name `R`
   (kind `rel`), followed by `k` tallies.
3. `Ans`.
4. Each rule, in list order. A rule is its head symbol (kind `head`), then its head arguments
   (kind `harg`), then its body atoms in order:
   * `x ≐ α` is `x` (kind `eqv`) followed by the symbols of `α`, each of kind `pterm` or
     `pvar`;
   * `R(y₁,…,y_k)` is `R` (kind `rsym`) followed by `y₁,…,y_k` (kind `rarg`).
5. The letters of the input word (kind `letter`).

Every list in the instance is written in full and in order, duplicates included.
Repetitions in `rels`, in `rules` or in a body are therefore kept, as `Problem.size` counts
them too.

### Letters

Each token is written with letters of `Sym` (`Spec.Tok.syms`). There are 45 letters: four
per kind, plus `tally`.

* **Numbers (letters, variables, relation symbols) are written in binary**, most significant
  digit first, with no leading zero:
  * `0` is the single letter `zero k`;
  * a positive `n` is `one k` (the leading `1`), followed by `bit k b` for each further
    binary digit `b`.

  A number `n` thus takes exactly `bits n = ⌊log₂ n⌋ + 1` letters (`Spec.length_numSyms`).
  This is the cost `Problem.size` charges for it.
* **Arities are written in unary**: the arity `k` of a declaration `(R, k)` is a run of `k`
  `tally` letters right after the name `R`. It is the size of the set of tally positions
  between that name and the next token that is not a tally.

Each kind has its own digit letters, so the role of every position can be read off its own
letter. A new number begins exactly at a letter `zero k` or `one k`, so consecutive numbers
of the same kind need no separator. This is what makes well-formedness a *local* condition
on pairs of consecutive letters (see below).

### Why binary for identifiers and unary for arities

Letters, variables and relation symbols are only compared for equality, but their values
are part of the instance, and `Problem.size` charges their binary length.

* Writing them in unary would break the no-padding bound `card_le`: a single letter
  `2^m` has size about `m`.
* Capping them is not possible: two different identifiers above the cap would become equal,
  and that changes the answer.

So they are written in binary.

An arity `k` only affects the answer through the test "the number of arguments of an atom
or of a rule head with symbol `R` is `k`", and through "`Ans` has arity `0`" (`Ans ∈ R` with
`ar(Ans) = 0`). It is never used by the semantics (`Problem.Accepts` does not read
`rels`). Every list of arguments in an instance `i` has length at most `Problem.size i`,
because each argument costs at least one bit.

The encoder therefore **caps** every arity: it replaces `k` by `min k (size i + 1)`
(`Spec.capInst`), and then writes the capped arity in unary. The capped arity equals a list
length exactly when the original one does, and it is `0` exactly when the original one is.
Names are unchanged, so the distinct-names condition is unaffected. Capping does not change
the answer, which is proved as `Spec.isYes_capInst`.

### Size bounds

`encoding.Univ i` is `Fin (ser (capInst i)).length`, so the size of the universe is the
length of the serialization. With `size = Problem.size` (`Spec.encoding_size`, by `rfl`):

* **no padding** (`card_le`, with `c = 1`, `d = 2`): the length is at most
  `(size i + 1)^2` (`Spec.length_ser_le`). The binary numbers take at most `size i` letters.
  The tallies take at most `size i + 1` letters per declaration, and there are at most
  `size i` declarations.
* **no compression** (`le_card`, with `c = 2`, `d = 1`): `size i ≤ 2 · length`
  (`Spec.size_le_length_ser`).
  * The `+1` that `Problem.size` adds per rule and per atom is covered by the at least one
    letter of the rule's head symbol or the atom's first number.
  * The binary cost `bits k` of an arity is at most `max(1, min k (size i + 1))`. The case
    `k = 0` is covered by the name of the declared symbol.

## The problem on finite structures

`Spec.problem` holds on a structure `A` when `A` is isomorphic to the word structure of
some word `s` with `Problem.IsYes (parse s)` (`Spec.Holds`). `Spec.parse` reads an instance
from a word:

1. it cuts the word into tokens, each beginning at a letter `zero k`, `one k` or `tally`;
2. it reads the parts of the instance through the kinds of the tokens.

`parse` is total. On a word that is not a serialization, every missing number is read as
`0` and extra material is ignored. Such words are not well formed, and `problem` is only
used together with `wellFormed` in `MainStatement`.

On serializations, `parse` inverts `ser` exactly (`Spec.parse_ser : parse (ser i) = i`).
Word structures are rigid: isomorphic word structures carry the same word
(`Spec.word_rigid`). So on the word structure of `ser j`, `problem` is exactly
`Problem.IsYes j` (`Spec.problem_word`).

Invariance under isomorphism holds by construction: the definition only refers to the
structure up to isomorphism.

## Well-formedness

`Spec.wfSentence` is the conjunction of these first-order sentences:

1. `lt` is irreflexive, transitive and total. It is therefore a strict linear order.
2. Every element satisfies at least one `sym c`, and no element satisfies two different ones.
3. There is an element.
4. The `lt`-least element carries a letter allowed first: `zero univ` or `one univ`.
5. The `lt`-greatest element carries a letter allowed last: a letter of any kind from
   `ans` on (`ans`, `head`, `harg`, `eqv`, `pterm`, `pvar`, `rsym`, `rarg` or `letter`), not
   one of kind `univ` or `rel`, and not a tally.
6. For every pair `x, y` of consecutive elements (`lt x y` with nothing in between), the
   letter `d` at `y` may follow the letter `c` at `x` (`Spec.Sym.next`). That is, one of
   these holds:
   * `d` continues the number of `c`: `c` is `one k` or `bit k _`, and `d` is `bit k _` of
     the same kind;
   * `d` begins a new token (`zero`, `one` or `tally`) whose kind may follow that of `c`
     in the token order above (`Spec.follow`).

   Note that `zero k` is never followed by a digit, so binary numbers have no leading
   zeros.

On word structures, these sentences say exactly that the word satisfies the list predicate
`Spec.LocalOK` (`Spec.realize_wf_iff`). The well-formed words are **exactly** the
serializations of instances (`Spec.localOK_iff`). Hence:

* `Spec.wellFormed_iff`: a finite structure is well formed **if and only if** it is
  isomorphic to the word structure of `ser j` for some instance `j`.

The arities of `j` here are arbitrary. A well-formed structure may carry a run of tallies
longer than `size j + 1`. Such a structure is not literally in the image of `encoding`
(which caps), but it is the serialization of `j` and is read back as `j`. Every encoded
instance is well formed (`Spec.localOK_ser`).

## The encoding

`Spec.encoding : Encoding L Problem.Instance`:

* `size := Problem.size`;
* `Univ i := Fin (serEnc i).length`;
* `relBool i` is `Spec.wordRel (serEnc i)`:
  * `lt x y` is `x < y`;
  * `sym c x` holds when the letter at position `x` is `c`.

`Spec.serEnc i` is the word that the encoder writes. It is `Spec.toksEnc i` with every
token written out by `Tok.syms`. `toksEnc` lists the same tokens as `toks (capInst i)`, but
it applies the cap while it writes each declaration: the declaration `(R, k)` becomes
`Spec.relToksC R (min k (size i + 1))`, which is the name `R` followed by
`min k (size i + 1)` tallies. `Spec.serEnc_eq` proves `serEnc i = ser (capInst i)`, so
everything said above about `ser (capInst i)` also holds for the encoder's word.

The encoder is a plain computable `def` with no recursion of its own. Binary digits come
from `Spec.binTail n = (Nat.bits n).reverse.tail`: `Nat.bits` lists the digits least
significant first, the reversal puts the most significant first, and the tail drops the
leading `1`. `Spec.binTail_lt` and `Spec.binTail_ge` give the two defining cases (`[]` for
`n < 2`, and `binTail (n / 2) ++ [n % 2 == 1]` otherwise). The cap uses `Problem.size`,
which is computable.

`Spec.faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)` is proved by
combining `Spec.serEnc_eq` with:

* `Spec.localOK_ser` with `Spec.realize_wf_iff`: the encoding is well formed;
* `Spec.problem_word` and `Spec.parse_ser`: `problem` computes `IsYes (capInst i)`;
* `Spec.isYes_capInst`: that is `IsYes i`.

## The decoding

`Spec.decoding : Decoding L wellFormed Problem.IsYes problem` uses the computable decoder
`Spec.dec`, which works on a presented structure `S`:

1. It checks, by exhaustive search over the finite universe, that `S` is a word structure
   (`Spec.IsWordPres`): `lt` is a strict linear order and every element carries exactly one
   letter. Otherwise it returns `none`.
2. It computes the rank of every element (the number of elements before it), and reads the
   word `read S`: the letters of the elements, in the order of their ranks.
3. It returns `some (parse (read S))`.

* **Soundness** holds on every word structure, well formed or not. `S` is isomorphic to the
  word structure of `read S` (`Spec.readEquiv`), so `problem` on `S` is
  `IsYes (parse (read S))`.
* **Totality**: the first two conjuncts of `wfSentence` imply `IsWordPres`
  (`Spec.isWordPres_of_realize`).

On a well-formed `S`, the decoded instance `j` satisfies `ser j = read S` (`Spec.ser_parse`).
So `S` is, up to isomorphism, the word structure of `ser j`.

The `#guard`s at the end of `Spec.lean` run the encoder, the parser and the decoder on a sample
instance (`Spec.sample`). One of them presents the positions in reverse order
(`Spec.wordPresRev`). In each case the decoder returns the instance with capped arities.

## Changes from the previous statement

The previous statement was rejected by the lint of the encoder, which flagged two places:

* `Spec.binTail` was defined by well-founded recursion on `n / 2`. It is now
  `(Nat.bits n).reverse.tail`, with no recursion of its own. Its value is unchanged:
  the two cases that used to be its definition are now the theorems `binTail_lt` and
  `binTail_ge`, and the proofs that use them are unchanged.
* `Spec.toks` called `relToks` partially applied, inside `flatMap`, so the linter could not
  tell that the number of tallies (the arity) is bounded. The encoder no longer goes
  through `toks` and `relToks`. It uses `Spec.serEnc` / `Spec.toksEnc`, which write each
  declaration as `relToksC R (min k (size i + 1))`, so the cap can be seen where the tallies
  are written. `Spec.serEnc_eq` shows that this is the same word as `ser (capInst i)`.
  `ser`, `toks` and `relToks` are kept for the parser and the proofs, and the decoder does
  not use them.

The vocabulary `L`, the problem `problem`, the sentence `wfSentence` (so also `wellFormed`),
the serialization format and the decoder are unchanged. One `#guard` was added: it checks
`serEnc sample == ser (capInst sample)` on the sample instance.

## Summary of the choices

1. **Strings as structures.** Instances are words over a finite alphabet, presented as
   ordered word structures with one unary predicate per letter. All the nesting of the
   instance (lists of rules, of atoms, of pattern symbols, of arguments) is carried by the
   order and by the kinds of the letters.
2. **Binary identifiers.** Letters, variables and relation symbols are written in canonical
   binary, so the universe size matches `Problem.size` up to a polynomial in both
   directions.
3. **Kind-specific digits.** Each role of a number has its own four letters, so
   well-formedness is a condition on consecutive pairs of letters and is first-order.
4. **Unary arities, capped.** Arities are runs of tallies, after capping at `size + 1`. This
   does not change the answer (`Spec.isYes_capInst`).
5. **The problem is read through the parser.** `problem` holds on a word structure whose word
   parses to a yes-instance. Well-formed structures are exactly the serializations
   (`Spec.wellFormed_iff`), so on them `problem` is exactly `Problem.IsYes` of the serialized
   instance.
6. **Non-empty structures only.** `wfSentence` requires an element, and an instance always
   has at least the universe variable.
7. **Junk.** Structures that are not word structures are not well formed, and are rejected
   by the decoder. Word structures that are not well formed are read by the lenient parser;
   they lie outside `wellFormed`.
