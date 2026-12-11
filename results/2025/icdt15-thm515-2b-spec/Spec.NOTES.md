# Notes on `Spec.lean`

This file states Theorem 5.15, item 2, second sentence, with the closing sentence of the
theorem, for ⪯^edit-dist-specialization-existence. The claim is coNP-completeness when the
number of examples is bounded. The concrete problem (`Problem.IsYes q`, with
`q : Problem.Param` holding the query arity and the bound on the number of examples) is
encoded as a problem on finite structures of a library vocabulary. `MainStatement` claims
two things for the restriction `wellFormed q ⊓ problem q`: membership in `coNP` for every
`q`, and `coNP`-hardness for some `q`.

## Overview: instances as word structures

An annotated CQ `(q, E)` is serialized as a word `ser x` over a five-letter alphabet `Tok`.
The encoded structure is the **word structure** of that word:

* the universe is the set of positions `Fin (ser x).length`;
* the binary relation `lt` is the strict order of the positions;
* for each token `t`, the unary predicate `tok t` marks the positions that hold `t`.

The vocabulary `L q` has these relation symbols (`Rel.lt`, `Rel.tok t`) and no function
symbols, so it is relational. It does not depend on `q`, because the fixed part is not
part of the input and is not encoded.

### Why a word structure

* **The numbers are names.** Relation symbols, database values and query variables are
  arbitrary natural numbers (`Problem.lean`). `Problem.size` counts each of them by the
  length of its binary representation (`natSize`).
  * Unary is ruled out by the size bounds: a single symbol `2^k` has size about `k`, so
    writing it in unary would break the no-padding bound `card_le`.
  * Capping is ruled out because it changes the answer. These numbers are identifiers, and
    the answer depends on which ones are equal: two distinct symbols capped to the same
    value become the same symbol.
  * Leaving the names out and keeping only their equality pattern is also ruled out. It
    breaks the no-compression bound `le_card`: an instance whose only fact uses the symbol
    `2^k` has size about `k`, but its structure would have constant size.

  So the numbers are written in binary. This is the only kind of number in the input. List
  lengths are not written as numbers at all: each entry contributes its own tokens.
* With binary names, the encoded structure determines the instance exactly. The problem
  then needs no invariance of `IsYes` under renaming. Lists keep their order and
  repetitions, and the order matters for answer variables, tuples and atom arguments. The
  count of repeated examples matters too, for the bound on the number of examples.
* The structure needs a linear order to read lists and binary digits in sequence. The
  hardness half of `coNP.Hard` uses ordered (relativized) first-order reductions, so a
  reduction can define a linear order on its output. Membership in coNP (`∀SO`) holds on
  all finite structures, ordered or not.

## The serialization (`ser`)

The tokens are `d0`, `d1` (binary digits), `endN` (end of a number), `item` (start of a list
entry) and `endL` (end of a list).

* A number `n` is written as its binary digits, least significant first, then `endN`. The
  digits are `Nat.bits n`, so there is no leading zero and `0` has no digits at all. The
  word has `Nat.size n + 1` tokens.
* A list is written by putting `item` before each entry, in order, and closing with `endL`.
* A fact or atom `R(a₁,…,aₙ)` is the number `R`, then the list `[a₁,…,aₙ]`.
* A data example `(I, a)` is the list of the facts of `I`, then the list `a`.
* A CQ is the list of answer variables, then the list of body atoms.
* An instance `(q, E)` is the CQ `q`, then the list `E⁺`, then the list `E⁻`.

Nothing is normalized. Lists are written in their input order and repetitions are kept,
exactly as `Problem.Instance` stores them. `ser` is injective (`ser_injective`) because
the parser `parse` inverts it (`parse_ser`).

### Size bounds

The serialization is linear in `Problem.size`, in both directions (`size_ser`):

    Problem.size x ≤ (ser x).length ≤ 2 · Problem.size x + 2.

Each number, list entry and record is charged at most twice its `Problem.size` cost, plus
one `endL` per list. The universe has exactly `(ser x).length` elements. Both
`Encoding.card_le` (constant 2) and `Encoding.le_card` (constant 1) are discharged by
`Encoding.linear_bound`, and `encoding_size` holds by `rfl`.

### Computability

The encoder `encRel` decides `lt` by comparing positions, and `tok t` by comparing the
token at a position with `t`. It is a plain `def`.

## The problem on structures (`problem q`)

`Spells A w` says that the structure `A` is the word structure of `w`. It holds when there
is a bijection `e : A ≃ Fin w.length` such that:

* `lt a b ↔ e a < e b`, and
* `tok t a ↔ w[e a] = t`.

The problem is then:

    problem q A  :=  ∃ x, Problem.IsYes q x ∧ Spells A (ser x)

In words, `A` is the word structure of the serialization of a yes-instance. This is the
usual problem attached to a language of encodings, read on word structures. It is
invariant under isomorphism (`spells_of_equiv`). A word that is not a serialization
(junk) is a no-instance. The concrete restrictions of the input (arity `q.arity`,
repetition-free and safe answer variables, consistent arities, at most `q.maxExamples`
examples) are part of `Problem.IsYes`. The problem does not repeat them.

## Well-formedness (`wfSentence q`)

The well-formedness sentence says that the structure is a word structure:

* `lt` is irreflexive, transitive and total, so it is a strict linear order of the finite
  universe;
* every element carries exactly one token: at least one (a disjunction over the five
  tokens), and never two distinct ones.

This is first-order. `realize_wfSentence` gives its meaning as plain propositions.

Every word structure that spells some word satisfies it (`wellFormed_of_spells`). In
particular every encoded structure does (`wellFormed_encoding`), and every yes-instance
of `problem q` does.

Some well-formed structures spell words that are not serializations. These structures are
no-instances of `problem q`, and the decoder maps them to a fixed concrete no-instance.
The same convention is used by the library's `bwDecoding`, where junk decodes to a no-instance.

## Faithfulness (`faithful q`)

The encoding is faithful for `wellFormed q ⊓ problem q`:

* If `IsYes q x`, the encoded structure is well-formed and spells `ser x`, via the identity
  bijection (`spells_encoding`).
* Conversely, suppose the encoded structure of `x` spells `ser y` for a yes-instance `y`.
  A finite structure spells at most one word (`spells_unique`), because the position of an
  element is the number of elements below it (`card_below`). So `ser x = ser y`, hence
  `x = y`.

## The decoder (`decoding q`)

The decoder takes a presented structure `S` and does the following:

1. It computes the rank of each element: the number of elements `lt`-below it.
2. It reads the word `word S`. Position `k` gets the first token, in a fixed order,
   carried by an element of rank `k`, and `d0` if there is none.
3. It parses the word with `parse`.
4. It returns the parsed instance `x` only if `Check S (ser x)` holds. This decidable check
   says that the ranks are distinct and below the size of `S`, that `S.card` is the length
   of the word, that `lt` agrees with the order of ranks, and that the tokens agree with
   `ser x` at each element's rank.
5. In every other case it returns `junk q`. This is a fixed instance whose query has
   arity `q.arity + 1`, so it is a no-instance (`junk_not_yes`).

The decoder always returns `some`, so `total` holds trivially. Soundness
(`decode_sound`) has two cases:

* If the check passes, `S` spells `ser x` (`spells_of_check`), and uniqueness of the
  spelled word gives the equivalence.
* If `S` spells `ser y` for some `y`, then the ranks are the positions and `word S = ser y`
  (`check_of_spells`). So the parse returns `y` and the check passes. The fallback to
  `junk q` is therefore used only for structures that are no-instances of `problem q`.

Both the decoder and the encoder are plain computable definitions. Running them on a small
instance gives the expected results. The decoder recovers the instance from its encoded
structure, and also from an isomorphic copy whose positions are listed in reverse order.

## Choices, summarized

* **Vocabulary:** a word structure, made of a strict linear order plus one unary predicate
  per token. It is the same for every `q`.
* **Numbers:** written in binary (`Nat.bits`, least significant first, terminated). No
  number is written in unary or capped, for the reasons given above.
* **Lists:** written in their stored order, with repetitions kept. Each entry is
  introduced by `item` and each list is closed by `endL`.
* **Junk words:** well-formed word structures whose word is not a serialization are
  no-instances of `problem q`, and the decoder maps them to `junk q`.
* **Fixed part:** the arity and the bound on the number of examples are not encoded. They
  enter only through `Problem.IsYes q`.
