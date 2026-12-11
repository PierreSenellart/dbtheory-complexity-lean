# Notes on Spec.lean

`Spec.lean` states Corollary 4.3, item 2 of Comer and Tannen ("`MA^Datalog_dec` and
`MA^sp-Datalog_dec` are EXP-complete") with the DescriptiveComplexity library, for the family of
problems `Problem.IsYes q` of `Problem.lean`. There is one problem for each value
`q : Problem.Param`, i.e. each query language `L ∈ {Datalog, sp-Datalog}` and each fixed EDB
schema `Σ`:

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.EXPTIME.Complete (Spec.wellFormed q ⊓ Spec.problem q)
```

Everything except `MainStatement` is proved, with no `sorry` and no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. `scripts/check.sh` prints `CHECK PASSED`.

## Overview of the encoding

An instance `x = ⟨Q, I, a⟩` is serialized as a word `Spec.ser C x` over a finite alphabet
`Spec.Tok`. It is then encoded as the **word structure** of that word:

* the universe is `Fin n`, the set of positions, where `n` is the length of the word;
* `lt i j` holds iff `i < j`;
* `tok t i` holds iff the token at position `i` is `t`.

This is the usual "string encoding" of a computational problem: the encoded structure is the
input text, written in a fixed alphabet.

I chose a word encoding over a "structural" one (elements for constants, variables, rules,
…) for the following reasons:

* `Problem.Instance` is deeply nested data: lists of rules, each with lists of literals, each
  with lists of terms, plus numbers. Argument order inside atoms matters, and so do duplicate
  list entries, because `Problem.size` counts them. All of this is written down directly in a
  word.
* The answer to `MA_dec` depends on the *names* of constants, variables and intensional
  symbols only through equality. A structural encoding with one element per name loses the
  name itself, and so it loses the binary length that `Problem.size` counts. The library's
  no-compression bound `le_card` then fails, as soon as a single name is exponentially large
  compared with the rest of the instance. Writing the names in binary inside a word keeps both
  size bounds of `Encoding`.
* The well-formedness condition is then plainly first-order (see below).

### Vocabulary (`Spec.L q`)

`Spec.L q` is `Spec.lang`, the same vocabulary for every `q`. It is relational, with:

* `lt : 2`, the order of the positions;
* `tok t : 1`, for each `t : Spec.Tok` (16 tokens), marking the positions that carry token `t`.

The schema `Σ` does not appear in the vocabulary. Extensional relation indices are numbers in
the word, like every other number. `Σ` enters only through `Problem.IsYes q` and through the
capping bound (below).

### Alphabet and levels

| level | tokens | role |
|---|---|---|
| 0 | `rule`, `ans`, `fact`, `tup` | start a rule / the answer predicate / a fact / an entry of the tuple |
| 1 | `hv`, `kEdb`, `kIdb`, `kEq`, `kNegEdb`, `kNeq` | start a head variable / a body literal of the given kind |
| 2 | `var`, `const`, `arg` | start a term (variable or constant) / an argument of a fact |
| 3 | `b0`, `b1`, `u` | binary digits; unary tally |

A *chunk of level k* is a token of level `k` followed by tokens of level `> k`.

### The serialization `Spec.ser C x`

`C : ℕ` is the bound at which every number written in unary is capped: such a number `n`
is written as `min C n` tally tokens. The encoder uses `C = Spec.bound q x` (see "Numbers").

```
ser x      = rule-chunk* · ans-chunk · fact-chunk* · tup-chunk*     (in the order of the lists)
rule-chunk = rule · sym(headSym) · (hv · bin(v))* · lit-chunk*      (head vars, then body literals)
lit-chunk  = kEdb    · un(min C R) · term*
           | kIdb    · sym(S)  · term*
           | kEq     · term · term
           | kNegEdb · un(min C R) · term*
           | kNeq    · term · term
term       = var · bin(x) | const · bin(c)
ans-chunk  = ans · sym(ans_P)
fact-chunk = fact · un(min C R) · (arg · bin(c))*
tup-chunk  = tup · bin(c)
sym(S)     = bin(S.name) · un(min C S.arity)
bin(n)     = digits of n in binary, least significant first (Nat.bits: no leading zero; 0 is empty)
un(k)      = u^k
```

Every list of `Problem.Instance` is written entry by entry, in order, duplicates included. The
order of the rules, of the body literals and of the facts does not change the answer, but it
is kept anyway, so that the instance is represented exactly as given.

### Reading a word: `Spec.parse`

`Spec.chunksAux p w` cuts a word into a prefix (the tokens before the first token satisfying
`p`) and the list of chunks, each starting with a token satisfying `p`. `Spec.parse` applies it
level by level:

* At level 0, the word is cut into chunks. Rules, facts and tuple entries are the chunks
  starting with `rule`, `fact` and `tup`, in order. The answer predicate is the first chunk
  starting with `ans`.
* Inside a rule chunk, the level-1 prefix is the head symbol. The `hv` chunks are the head
  variables, and the literal chunks are the body.
* Inside a literal or fact chunk, the level-2 prefix is the symbol (or the relation index).
  The `var`/`const` (resp. `arg`) chunks are the arguments.
* A number in binary is read from the digit tokens of its segment. A number in unary is the
  number of `u` tokens of its segment. An intensional symbol reads both from the same segment.

`Spec.parse` reads **every** word. Its junk conventions only matter for words that are not
serializations:

* a token out of place is ignored;
* a missing answer predicate is `⟨0, 0⟩` (`Spec.dfltSym`);
* a missing argument of an equality or inequality literal is the variable `0` (`Spec.dfltTerm`),
  and extra arguments of such a literal are ignored;
* only the first `ans` chunk counts.

The round trip is `Spec.parse_ser : parse (ser C x) = capInst (capF C) x`, where
`Spec.capF C n = min C n` and `Spec.capInst g x` applies `g` to every intensional arity and
every extensional relation index of `x`. (`capInst` and `capF` are used in proofs only; the
encoder itself never handles a function on numbers.)

## Numbers: unary where possible, binary otherwise

The bound `card_le` of `Encoding` forbids unary for a number that can be exponential in
`Problem.size`. Each kind of number gets the following treatment.

* **Variable names, constants, names of intensional symbols: binary.** These are arbitrary
  numbers. Writing them in unary would violate `card_le`. Capping them is not allowed, because
  it would merge distinct names and change the answer. So they are written in binary, with
  exactly `Nat.size n` digit tokens.
* **Arities of intensional symbols, indices of extensional relations: unary, capped.** The
  encoder writes `min B n` tally tokens, where `B = Spec.bound q x = Problem.size x + |Σ|`.
  `B` is polynomial in the size of the instance (`|Σ|` is fixed by `q`). Capping does not
  change the answer (`Spec.isYes_capInst_iff`):
  * in a yes-instance, every arity equals the length of a list of the instance (head
    variables, arguments of an intensional atom, the tuple). Such a length is `< size x`.
  * every extensional index of a body atom or of a fact is `< |Σ|`.
  * so in a yes-instance no such number exceeds `B` and the cap does nothing. Conversely, if
    the capped instance is a yes-instance, then all capped numbers are `< B`. Hence they were
    not changed, and the capped instance is the original one.
* With `B ≥ size x`, `min B n + 1 ≥ numSize n`, so the unary numbers still account for the
  binary length that `Problem.size` charges them.

## Size bounds (fields of `Spec.encoding`)

Let `s = Problem.size x`, `k = |Σ|` and `n` the length of the word. Then:

* `card_le`: `n ≤ (B + 1) · s ≤ (k + 1) · (s + 1)²` (`Spec.length_ser_le`). Every binary number
  takes at most `numSize` tokens and every unary number at most `B`. Each marker token is
  paid for by the constant overhead that `Problem.size` adds for terms, literals and lists.
* `le_card`: `s ≤ 4n + 5 ≤ 9 · (n + 1)` (`Spec.size_le_length_ser`), using `numSize m ≤
  (digits of m) + 1` in binary and `numSize m ≤ min B m + 1` in unary. Duplicates in the lists
  of the instance are written out, so they cannot inflate `Problem.size` without making the
  word longer.

`Spec.encoding_size : (encoding q).size = Problem.size` holds by `rfl`.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence q` (the same for every `q`) is the first-order sentence saying that the structure
is a word structure:

* `lt` is irreflexive, transitive and total, i.e. a strict linear order;
* every element carries at least one token, and no element carries two distinct tokens.

`Spec.realize_wordSentence` proves that it means exactly `Spec.IsWord`. It does **not** require
the word to be a well-formed serialization: since `Spec.parse` reads every word, every word
structure represents an instance (the junk conventions above). I therefore did not encode the
grammar of serializations in the sentence. The structures it cuts out are those that are a word
at all, i.e. those on which reading a text along an order makes sense.

## The problem (`Spec.problem`)

`problem q` holds of a structure `A` iff there is a word `w` such that `A` is isomorphic to the
word structure of `w` and `Problem.IsYes q (Spec.parse w)` holds (`Spec.ProblemHolds`). This is
isomorphism-invariant by construction. On a word structure the word is unique: two isomorphic
word structures spell the same word (`Spec.eq_of_equiv`). So on well-formed structures the
problem is "the input text, read as an instance, is a yes-instance of `MA_dec`". The problem
is false on structures that are not word structures.

## Faithfulness (`Spec.faithful`)

For every instance `x`: `IsYes q x ↔ (wellFormed q ⊓ problem q) (encoding of x)`. This holds
because:

* the encoded structure is a word structure;
* its word `ser (bound q x) x` is the only word it spells;
* `parse` of that word is `capInst (capF (bound q x)) x`, which has the same answer as `x`.

## Decoding (`Spec.decoding`)

`Spec.decode : FinPresentation Spec.lang → Option Problem.Instance` is computable (it is
compiled by `scripts/CheckSpec.lean`):

1. `Spec.wordCheck` decides, by finite enumeration, the conditions of `Spec.IsWord` on the
   presented relation table. If they fail, the result is `none` (junk).
2. Otherwise the word `Spec.wordOf S` is read along the order. The position of an element is
   its rank (the number of elements before it, `Spec.rank`). Its token is the unique token it
   carries (`Spec.tokAt`).
3. The result is `some (parse (wordOf S))`.

Soundness: the presented structure is isomorphic to the word structure of `wordOf S`
(`Spec.wordEquiv`), so `problem q` holds of it iff `parse (wordOf S)` is a yes-instance.
Totality: a structure satisfying `wfSentence` passes `wordCheck`.

## Summary of choices

1. The encoded structures are word structures (an order plus one unary predicate per token).
   The vocabulary does not depend on `q`.
2. The serialization uses level-ranked marker tokens, so that a word is cut into nested chunks
   without brackets. It keeps every list entry, in order, duplicates included.
3. Names (variables, constants, intensional symbol names) are written in binary. Intensional
   arities and extensional relation indices are written in unary, capped at
   `Problem.size x + |Σ|`, which provably does not change the answer.
4. The parser reads every word, with explicit junk conventions. Well-formedness is "being a
   word structure", a first-order sentence.
5. The problem is "isomorphic to the word structure of a word that parses to a yes-instance".
6. The decoder checks the word-structure conditions, reads the word along the order by ranks,
   and parses it.

## Changes from the previous statement

The previous statement was rejected by the lint of the encoder (`scripts/CodingLint.lean`).
Its serializer took the capping as a *function* `g : ℕ → ℕ` (`Spec.capFn q x`) and wrote
`serUn (g n)`, that is, `List.replicate (g n) .u`. The linter cannot see that the length of this
repetition is bounded by a count. So it required `g` to be fixed, and then also the symbols,
rules and facts passed to the serializer.

The vocabulary, the problem on structures, the well-formedness sentence, the parser and the
decoder are unchanged. Only the serializer changed:

* `Spec.serSym`, `Spec.serLit`, `Spec.serRule`, `Spec.serFact`, `Spec.ansChunk`,
  `Spec.topChunks` and `Spec.ser` now take the cap bound `C : ℕ` instead of a function. A number
  `n` written in unary becomes `serUn (min C n)`. The encoder calls `ser (bound q x) x` with
  `bound q x = Problem.size x + q.schema.length`, which the linter recognizes as a count. So
  every repetition is bounded by a count.
* The bound is written first in `min C n`. The linter reads a minimum as a count as soon as
  one of its arguments is one, and it tries the first argument first.
* `Spec.capFn` was removed. The proofs use `Spec.capF C = fun n => min C n` (with
  `capInst (capF C)`). The size lemmas take hypotheses on `min C n` instead of on `g n`.
  The encoded word is exactly the same as before; only the argument order inside `min`
  changed.

Nothing of substance changed in the encoded word, so the encoding, the faithfulness argument
and the size bounds are the same. `scripts/check.sh` prints `CHECK PASSED`, and the lint
reports no flag on either side. The only recursions it reports are on the decoder side,
`Spec.chunksAux` and `Spec.ofBits`, and it accepts both.
