# Notes on `Spec.lean`

`Spec.lean` states Corollary 6.4, item 2, of *Minimizing Conjunctive Regular Path Queries*
(Figueira, Morvan, Romero) with the DescriptiveComplexity library: for both fixed parts
`q : Problem.Param` (the CRPQ and the UCRPQ minimization problems, input queries forest-shaped),
the problem on well-formed structures is PSPACE-hard:

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed q ⊓ Spec.problem q)
```

`MainStatement` is neither proved nor assumed. Everything else is proved without `sorry` and
without new axioms. `scripts/check.sh` prints `CHECK PASSED`.

## Overview

| Declaration | Role |
|---|---|
| `Spec.Tok`, `Spec.DigitKind` | The finite alphabet of tokens that instances are serialized into. |
| `Spec.instToks` | The serialization of an instance, a list of tokens (a word). |
| `Spec.parseInst` | Reads an instance back from a word (`parseInst (instToks I) = I`, theorem `parseInst_instToks`), by cutting it at its marks (see "Parsing"). |
| `Spec.parseRegB`, `Spec.regStep`, `Spec.readReg` | Read a regular expression in prefix notation, as a recursion on a budget (`Coding.Budget.fix`). |
| `Spec.L q`, `Spec.Rel` | The vocabulary: `tok t` (unary, one per token `t`), `lt` (binary), `sub` (binary). |
| `Spec.encoding q` | The encoding: the universe of `I` is `Fin (instToks I).length`, the positions of its word. |
| `Spec.encoding_size` | `(encoding q).size = Problem.size` (by `rfl`). |
| `Spec.problem q` | The problem on structures: the structure is a word whose instance is a yes-instance. |
| `Spec.wfSentence q`, `Spec.wellFormed q` | The first-order well-formedness condition. |
| `Spec.faithful q` | `IsYes q I ↔ (wellFormed q ⊓ problem q) (encoding of I)`. |
| `Spec.decoding q` | A computable decoder of presented structures, sound, and total on well-formed ones. |

The vocabulary, the encoding, the well-formedness sentence and the decoder do not depend on `q`.
Only `problem q` does, through `Problem.IsYes q`. The `Problem.Instance` type is the same for both
problems: a CRPQ-problem instance whose query does not consist of exactly one CRPQ is still an
instance (a no-instance, see `Problem.NOTES.md`), so it is encoded and well-formed like any other.

## The serialization

An instance `I = (A, Γ, k)` becomes the word

```
(LET n)*  (CQ (OUT n)* (ATOM R SRC n TGT n)*)*  BOUND n
```

where:

* the letters of `A` come first, in increasing order (`Finset.sort`), each after a `letMark`;
* the CRPQs of the query follow in list order, each after a `cqMark`. A CRPQ lists its output
  variables in order (each after an `outMark`), then its atoms in order;
* an atom `x —L→ y` is `atomMark`, then the regular expression `L` in prefix (Polish) notation,
  then `srcMark` with `x`, then `tgtMark` with `y`;
* a regular expression is one token per constructor (`zero`, `eps`, `char`, `plus`, `comp`,
  `star`). The letter of `char a` follows its `char` token;
* the bound `k` comes last, after `boundMark`;
* every number `n` above is written in binary, most significant digit first, without leading
  zeros (`0` is the single digit `0`), as `Problem.bits n` digit tokens (`binDigits`,
  `length_binDigits`).

**Digit tokens are tagged by the kind of number they belong to**: `digit d b`, where `d` is one of
letter of the alphabet, output variable, source variable, target variable, letter of a `char`, or
bound. The tag makes the allowed successions of tokens a fixed finite relation (`Spec.follows`).
Without it, which token may follow a run of digits would depend on the mark before the run.
The tag carries no information beyond what the word already determines.

The lists in `Problem.Instance` (query, output variables, atoms) are written in order, so the word
determines them exactly. The alphabet is a `Finset`, written sorted.

## Numbers: binary everywhere

The task asks to favor unary encodings of numbers, as the size of a marked set, wherever the size
bounds allow it. They allow it for no number of this problem:

* **Letters and variables.** `Problem.size` counts each of them by its binary length `bits n`. A
  unary encoding would put `n` elements in the universe for a number of size `bits n`, so the
  no-padding bound `card_le` would fail. Capping them is not an option either: replacing a letter
  or variable `n` by `min n B` would merge distinct letters or variables and change the answer.
* **The bound `k`.** Capping is possible here: `min k B`, with `B` the maximum number of atoms of
  a disjunct, does not change the answer, since the input query itself is then a witness whenever
  the input conditions hold. But a capped unary `k` would break the no-compression bound
  `le_card`. `Problem.size` counts `bits k`, so an instance with an empty query and a huge `k`
  has an arbitrarily large size and a bounded universe. So `k` is written in binary, uncapped.

With binary numbers the encoding is linear in both directions:
`Problem.size I ≤ (instToks I).length ≤ 2 * Problem.size I` (`length_instToks_bounds`). A
number `n` takes `bits n` tokens and a regular expression `r` takes `regSize r` tokens, exactly
what `Problem.size` counts for them. The marks add at most one token per number, one per CRPQ
(counted 1 by `crpqSize`), three per atom (whose `atomSize` is at least 3), and one for the
bound.

## Parsing

`Spec.parseInst` reads an instance from a word. Every recursion it uses is one the linter
accepts (see "Changes from the previous statement" below).

* **Pieces between marks.** `piece m i l` is the `i`-th piece of `l` cut at the occurrences
  of the token `m` (`List.splitOn`), or the empty list if there are fewer pieces.
  `parseNumList m l` gives the values of the pieces after the first one. These are the numbers
  that follow the occurrences of `m`.
* **Instance.** The word is cut at `boundMark`. Piece 0 is the body. Piece 1 holds the
  digits of `k`. The body is cut at `cqMark`. Piece 0 holds the letters of the alphabet (read
  with `parseNumList letMark`, then turned into a `Finset`). Each later piece is one CRPQ
  (`parseCQ`).
* **CRPQ.** A piece is cut at `atomMark`. Piece 0 holds the output variables
  (`parseNumList outMark`). Each later piece is one atom (`parseAtom`).
* **Atom.** A piece is cut at `srcMark`. Piece 0 is the regular expression (`readReg`).
  Piece 1 is cut at `tgtMark` into the digits of the source and the digits of the target.
* **Numbers.** `numVal` reads the run of digits at the head of a list as a binary number
  (`parseNum`, a structural recursion with an accumulator). `numLen` is the length of that
  run.
* **Regular expressions.** `parseRegB = Coding.Budget.fix regStep` reads an expression in
  prefix notation. It returns the expression and the number of tokens it spans. For `plus` and
  `comp`, the second argument is read at `l.drop p.2`, where `p.2` is the span of the first
  argument. A missing or unexpected token reads as `0` and spans no token. Each call spends one
  unit of the budget. `readReg l` runs it with the budget `2 * l.length + 1`, which is a count.
  The default `(0, 0)` would be returned if the budget ran out. It never runs out: theorem
  `parseRegB_run_isSome` shows that this budget suffices on every list of tokens. A read that
  spans `c` tokens makes at most `2c + 1` calls (`fixAux_regStep_some`). On a serialized
  expression, the read returns that expression and its number of tokens
  (`fixAux_regStep_regToks`, `readReg_regToks`).

The cutting is correct on serializations because each mark has a higher rank (`Tok.rank`)
than every token inside the pieces it separates:

`boundMark` > `cqMark` > `atomMark` > `outMark`, `letMark` > `srcMark` > `tgtMark` >
regular-expression and digit tokens.

`splitOn_flatMap` and `splitOn_two` then give the pieces exactly.

## The vocabulary and the encoded structure

The universe of the encoding of `I` is `Fin (instToks I).length`. The relations are computed by
`Spec.wordRel` (a `Bool`-valued, computable function):

* `tok t x` holds iff the token at position `x` is `t`;
* `lt x y` holds iff `x < y`;
* `sub x y` holds iff position `x` starts a regular expression (its token is one of the six
  constructor tokens) and `y` is the last position of that expression, i.e.
  `y + 1 = x + termLen (drop x w)`, where `termLen` is the number of tokens spanned by the
  regular expression that `readReg` reads at position `x`.

**Why `sub`.** The order and the tokens alone determine the word. But whether a block of tokens
in prefix notation is a single, complete regular expression is a counting property, not a
first-order one. `sub`, the end position of each subexpression, makes it first-order checkable by
local conditions (see `wfSubLeaf` to `wfAtom` below). In a well-formed structure `sub` is
determined by the word, so it adds no information.

## The problem on structures

`Spec.IsWord q A w` says that the structure `A` *is* the word `w`: there is a bijection
`e : A ≃ Fin w.length` such that `lt a b ↔ e a < e b`, and every element carries exactly the
token of its position (`tok t a ↔ w[e a] = t`). Such a word is unique (`IsWord.unique`): an
order-preserving bijection between two `Fin n` is the identity.

`Spec.problem q` holds on `A` iff `A` is some word `w` and `Problem.IsYes q (parseInst w)`. It
is isomorphism-invariant by construction (`IsWord.iso`), since it reads only the order and the
tokens. On a structure that is not a word (the order is not a strict linear order, or some
element carries no token or several tokens), the problem is false. On words that are not
serializations, `parseInst` reads the pieces between the marks, whatever they contain. Such structures are excluded by
`wellFormed`, so this has no effect on `wellFormed q ⊓ problem q`. The problem ignores `sub`.

Defining the problem through the parser `parseInst` keeps its semantics exactly that of
`Problem.IsYes`: regular expressions, graph databases and equivalence are not re-encoded in
first-order logic. The decision problem only reads the word off the structure.

## Well-formedness

`wfSentence q` is the conjunction of the following first-order sentences, each its own
definition. `succF`, `firstF`, `lastF`, `regF` and `digitF` are formula builders (successor for
`lt`, first and last position, "starts a regular expression", "carries a digit of kind `d`").

| Sentence | Condition |
|---|---|
| `wfNonempty` | The universe is nonempty. |
| `wfIrrefl`, `wfTrans`, `wfTotal` | `lt` is a strict linear order. |
| `wfOneTok` | Every element carries exactly one token. |
| `wfFirst` | The first token is `letMark`, `cqMark` or `boundMark`. |
| `wfLast` | The last token is a digit of the bound. |
| `wfFollows` | Any two consecutive tokens `a b` satisfy `follows a b`. |
| `wfSubDom` | `sub x y` only when `x` starts a regular expression. |
| `wfSubFun` | Every position that starts a regular expression has exactly one `sub`-end. |
| `wfSubLeaf` | `0` and `ε` end where they start. |
| `wfSubChar` | `char` ends at the last digit of the run of letter digits that follows it (a nonempty run). |
| `wfSubStar` | `star` ends where its argument, which starts right after it, ends. |
| `wfSubBin` | `plus` and `comp` end where their second argument ends. The first argument starts right after the token, the second right after the end of the first. |
| `wfAtom` | The regular expression starting right after an `atomMark` is followed by `srcMark`. |

`follows` (the allowed successions) is the local skeleton of the serialization grammar. A letter
digit is followed by a letter digit, `letMark`, `cqMark` or `boundMark`. `cqMark` is followed by
`outMark`, `atomMark`, `cqMark` or `boundMark`. An output-variable digit is followed by its own
kind, `outMark`, `atomMark`, `cqMark` or `boundMark`. `atomMark`, `plus`, `comp`, `star` are
followed by a regular-expression token. `zero`, `eps` and letter-of-`char` digits are followed
by a regular-expression token or `srcMark`. `char` is followed by a letter-of-`char` digit.
`srcMark` and its digits lead to `tgtMark`. Target digits are followed by their own kind,
`atomMark`, `cqMark` or `boundMark`. Bound digits are followed only by bound digits, and each
mark is followed by a digit of its kind.

**What the well-formed structures are.** Up to isomorphism, the finite structures satisfying
`wfSentence q` are exactly the words generated by the grammar of the serialization above, together
with their subterm relation `sub`. The local conditions force the regular skeleton of the word,
with the regular-expression parts approximated by "regular-expression tokens and letter digits".
By induction from the last position down, the `sub` conditions force every position that starts
a regular expression to start a well-formed expression in prefix notation ending at its `sub`-end.
`wfAtom` then forces the block after each `atomMark` to be exactly one expression. This is an
informal argument: the Lean development proves only that every encoded instance is well-formed
(`wellFormed_encoding`) and that every well-formed structure decodes (`decoding`).

The well-formed structures are slightly more than the image of the encoder. The well-formed words
also allow:

* the letters of the alphabet in any order and with repetitions (the encoder writes them sorted
  and without repetition). Sortedness of binary numbers is not first-order expressible here;
* numbers with leading zeros.

Each such word still represents exactly one instance: the alphabet is the set of the listed
letters, and numbers are read with their value. `parseInst` reads it, and `decoding` decodes it to
that instance. These are alternative representations of instances, not junk.

The sentences use only the vocabulary. They do not mention any property of the queries
(forest-shapedness, letters belonging to the alphabet, arities). Those conditions are part of
`Problem.IsYes` (see `Problem.NOTES.md`), and forest-shapedness is not first-order anyway.

## Faithfulness

`faithful q : (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q)` combines:

* `wellFormed_encoding`: every encoded instance satisfies `wfSentence q`. The word `instToks I`
  satisfies list-level conditions (`GoodWord`: first and last tokens, `follows` between
  consecutive tokens, and at each position starting a regular expression, resp. an atom, the
  serialization of an expression, resp. an atom, follows). Each sentence is then checked on the
  structure of such a word (`good_*`, `wf_word`);
* `isWord_encoding` and `parseInst_instToks`: the encoding is the word `instToks I`, whose
  instance is `I`, so `problem q` holds on it iff `Problem.IsYes q I`.

## Decoding

`decoding q` has the computable decoder `Spec.decode q : FinPresentation (L q) → Option
Problem.Instance`:

1. `presOk` checks, by `decide` over the finite universe and the finite set of tokens, that `lt`
   is a strict linear order and that every element carries exactly one token. Otherwise the
   decoder returns `none`;
2. the position of an element is its `rank`, the number of elements before it. The word
   `presWord` lists the tokens of the elements by increasing rank;
3. the decoder returns `parseInst` of that word.

Soundness (`decode_sound`): when the check passes, the presented structure is the word
`presWord` (`isWord_presWord`), so `problem q` holds on it iff its parsed instance is a
yes-instance. Totality (`decode_total`): a well-formed structure satisfies the four conditions
checked by `presOk`.

## Tests

The file ends with `#guard` tests on a small instance (`testInst`). They check:

* the word length;
* the round trip through the parser;
* the lengths of two subexpressions, as computed for `sub`;
* decoding the presentation of the encoding back to the same instance. This is run both on the
  encoding as is and on a presentation that lists its elements in reverse order.

A last test reads a well-formed word that is not the image of an instance (`testWord`). Its
letters are out of order, repeated, and one has a leading zero. The test checks that the word
reads as the expected instance.

## Changes from the previous statement

The previous statement (in `previous/`) was rejected by the linter of the encoder and the decoder
(`scripts/CodingLint.lean`). The linter flagged four recursions of the decoder:

* `parseNums`, `parseAtoms` and `parseCQs` were recursions on a fuel. Each passed to its
  recursive call the rest of the list, as returned by another parser (`parseNum`,
  `parseAtom`, `parseNums`/`parseAtoms`).
* `parseReg` called itself on the rest returned by its own recursive call.

Changes:

* **Parser (the only change of substance).** `parseNums`, `parseAtoms`, `parseCQs` and
  `parseReg` are gone.
  - The lists of letters, output variables, CRPQs and atoms are read by cutting the word at
    the marks that start their items (`List.splitOn`, see "Parsing"). This needs no
    recursion.
  - Regular expressions are read by `parseRegB`, a recursion on a budget
    (`Coding.Budget.fix`). It is run with the count `2 * l.length + 1` as budget. For a binary
    constructor, its second argument starts at `l.drop p.2`, as the linter allows.
  - `parseNum`, which the linter accepted, is kept.
* **`termLen`.** The `sub` relation of the encoding now measures a subexpression with
  `readReg` (`termLen l = (readReg l).2`) instead of the old `parseReg`. Its value on
  serializations is unchanged: the number of tokens of the subexpression.
* **Unchanged.** The vocabulary, the serialization, the problem on structures, the
  well-formedness sentence, and the decoder's outer structure (`presOk`, `rank`, `presWord`,
  then `parseInst`). The problem is still defined through `parseInst`, now the new parser.
* **Same reading on well-formed words.** The well-formed words are the serializations, up to
  the order and repetition of the letters of the alphabet and leading zeros in numbers. Both
  parsers read every such word as the instance it represents. This is an informal argument,
  like the description of the well-formed structures above; `testWord` checks one case.
* **Encoder side.** The linter still flags, on the encoder side, the recursions `binDigits`
  (well-founded) and `regToks` (two recursive calls). The encoder side is not linted for a
  hardness statement (`scripts/lint-sides` is `dec`), so these do not block the check. The
  decoder side has no flag.
