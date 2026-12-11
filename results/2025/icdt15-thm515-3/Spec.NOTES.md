# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15(3) of ten Cate, Kolaitis, Lutz, *Query Repairs*
(ICDT 2025): ⪯^edit-dist-Repair-Verification is Π^p_2-hard and in Σ^p_3. The
problem is `Problem.IsYes` on `Problem.Instance` (see `Problem.NOTES.md`). The
statement `MainStatement` is the conjunction of membership of
`Spec.wellFormed ⊓ Spec.problem` in `SigmaP 3` and its hardness for `PiP 2`.

## Overview: instances as words

An instance is written as a **word** over a six-letter alphabet (`Spec.Tok`). The
word is then presented as a finite structure in the standard way:

* the universe is the set of positions of the word;
* `lt` (binary) is the strict order of the positions;
* one unary predicate per letter marks the positions that carry it.

The vocabulary is `FirstOrder.Language.editRepairWord`, declared with the library's
`fo_language` command. Its symbols are `erwLt`, `erwDigit0`, `erwDigit1`,
`erwEndNum`, `erwEndList`, `erwEndItem` and `erwEndGroup`. `Spec.L` is this
vocabulary, and `Spec.tokRel` maps each letter to its predicate.

## The word of an instance (`Spec.serialize`)

The alphabet has two binary digits, `digit0` and `digit1`, and four delimiters,
one per nesting level:

| level | delimiter | closes |
|---|---|---|
| 1 | `endNum` | a natural number |
| 2 | `endList` | a list of natural numbers |
| 3 | `endItem` | a query or a data example |
| 4 | `endGroup` | one of the four parts of the instance |

* **Natural numbers** are relation names, variables and values. Each is written in
  binary, least significant digit first, as `Nat.digits 2 n` (so `0` is the empty
  digit string), and closed by `endNum` (`serNum`, `serNums`).
* **An atom** `R(t₁,…,tₙ)` is written as the list of numbers `R, t₁, …, tₙ`
  (`atomNums`). Its relation name comes first; the arity is the length of the rest.
* **A query** `q(x̄) :- α₁,…,αₘ` is written as the list `x̄`, then one list per body
  atom, each closed by `endList`. **A data example** `(I, ā)` is written the same
  way: the tuple `ā`, then one list per fact (`serItem`, `serCQ`, `serEx`).
* **An instance** consists of four parts, each closed by `endGroup`: the query `q`,
  the candidate `q′`, the positive examples, and the negative examples. Each part is
  a list of items closed by `endItem`, so the first two parts contain exactly one
  item each.

Every list of the concrete instance is written in its order, with its duplicates.
That covers body atoms, facts, examples, argument lists, answer variables and
tuples. The encoding therefore loses nothing:
`parse_serialize : parse (serialize x) = x`.

### Why the numbers are in binary

Every number in an instance is an identifier: a relation name, a variable or a
value. `Problem.size` counts it by its bit length. None of the number
representations the task suggests satisfies the two size bounds of `Encoding`:

* **Unary** would violate `card_le`, the bound against padding. A single name `n`
  costs `bitLen n` in the size but would need `n` elements.
* **Capping** a name at a polynomial bound changes the answer. Names are compared
  for equality, so capping merges distinct variables, values or relation names.
* **One element per distinct name** would violate `le_card`, the bound against
  compression. An instance with one name of bit length `k` has size about `k` but
  only a constant number of elements. This holds even if the names are first
  renamed to small numbers and written in unary.

So no number is written in unary. Lengths (arities, numbers of atoms or examples)
are not written as numbers at all: they are the number of delimited segments.

### Size

`length_serialize` gives `size x ≤ |serialize x| ≤ 3 · size x + 6`. A number `n`
takes between `bitLen n` and `bitLen n + 1` letters, counting its delimiter. Every
atom, query and example adds at least one delimiter, matching the `+ 1` in
`atomSize`, `cqSize` and `exampleSize`. Both bounds of `Encoding` are therefore
linear (`card_le` with constant 6, `le_card` with constant 1).

## Reading a word (`Spec.parse`)

`parse` is the inverse reading. It is **total on all words**: every word over the
alphabet reads as some instance.

* At each level, `splitBy d` cuts the word into the segments closed by `d`. A
  trailing segment that `d` does not close is dropped.
* A number reads its digits least significant first. Any letter other than
  `digit1` counts as `0`, so trailing zero digits are allowed.
* An item reads its first list of numbers as the head or tuple, and each further
  list as an atom (relation name first). An empty list reads as the atom with
  relation name `0` and no arguments. An item without lists reads with an empty
  head or tuple.
* The instance reads the first item of the first and second parts as `q` and `q′`
  (the empty query if the part is empty), and every item of the third and fourth
  parts as positive and negative examples. Missing parts read as empty, and parts
  or items beyond these are ignored.

Because the reading is total, a word that is not the exact serialization of an
instance is not junk. It reads as an instance like any other word, and the problem
decides it through that instance. So the well-formedness condition below only has
to say that the structure is a word.

## The problem on structures (`Spec.problem`)

`Spec.Accepts A` holds when some list `l` satisfies three conditions:

1. it enumerates every element of `A`;
2. it is strictly increasing for `lt` (`List.Pairwise Lt`);
3. the word `l.map tokAt` reads (`parse`) as a yes-instance of `Problem.IsYes`.

`problem` is `Accepts`, bundled with its isomorphism invariance
(`accepts_of_equiv`). If `lt` is a strict linear order, the enumeration is unique
(`eq_of_enum`), so the problem reads *the* word of the structure.

The letter read at a position is `tokAt`. It is the letter the position carries,
looked up in the order `digit1`, `endNum`, `endList`, `endItem`, `endGroup`, and
`digit0` if the position carries none of these (`chooseTok`). On well-formed
structures every position carries exactly one letter, so this order has no effect.

The problem is stated through `Problem.IsYes` rather than by restating the
semantics (homomorphisms, cores, edit distance, repairs) over structures. The
structure-level problem is then the concrete problem composed with the reading of
words, with no second formalization of the semantics to compare against.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence, written with the library's `fo%` syntax. It
says the structure is a word:

* `lt` is irreflexive, transitive and total (`x = y ∨ lt(x,y) ∨ lt(y,x)`), i.e. a
  strict linear order;
* every element carries exactly one of the six letters.

`realize_wfSentence` states its meaning as `IsWord`. `wellFormed` is
`DecisionProblem.ofSentence wfSentence`, and `wellFormed ⊓ problem` is the set of
words whose reading is a yes-instance.

## The encoding (`Spec.encoding`)

The encoded structure of an instance `x` has universe `Fin (serialize x).length`.
There, `lt` is `<` and the predicate of letter `t` holds at position `k` exactly
when `(serialize x)[k] = t` (`relOf`). The encoder is a plain computable `def`, and
its declared size is `Problem.size` (`encoding_size` holds by `rfl`).

`faithful` states `IsYes x ↔ (wellFormed ⊓ problem) (encoding x)`. The encoded
structure is a word (`enc_isWord`). Its increasing enumeration is `List.finRange`,
which carries exactly `serialize x`, and that word reads back as `x`.

## The decoding (`Spec.decoding`)

The decoder `decode` takes a presented structure `S` (a `FinPresentation`) and
works as follows:

1. It checks, by finite enumeration, that `lt` is a strict linear order
   (`isOrderB`). If it is not, it returns `none`.
2. It sorts the positions by `lt` using `List.mergeSort` (`sortedB`).
3. It reads the letter of each position with the same order as `tokAt` (`tokB`),
   and parses the resulting word (`wordB`).

On a returned instance `i`, `IsYes i` agrees with `problem` on `S`
(`decode_sound`). On a nonempty well-formed `S`, `lt` is a strict linear order, so
the decoder returns an instance (`decode_total`). The decoder does not check the
letters, because the reading is defined on every structure with a strict linear
order. All of `decode`, `isOrderB`, `sortedB`, `tokB` and `wordB` are computable.

## Summary of choices

* **Words rather than a structure with atoms and positions as elements.** The word
  presentation records every list of the instance in order, and every number
  exactly, so the encoding is injective and its reading is a list function proved
  correct once (`parse_serialize`). Isomorphic encodings are encodings of the same
  instance.
* **A linear order in the vocabulary.** It gives the order of the word: of digits
  within a number, and of entries within each list.
* **Binary numbers, least significant digit first**, closed by a delimiter. See
  above for why unary and capping are excluded.
* **Distinct delimiters per nesting level**, so that each level is read by cutting
  at its own delimiter.
* **Well-formedness says only "this is a word".** The reading is total, so
  syntactically unusual words are instances, not junk.
* **The problem goes through `Problem.IsYes`** via the reading of the word, with no
  separate structure-level semantics.
