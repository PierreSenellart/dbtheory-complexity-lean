# Notes on `Spec.lean`

`Spec.lean` states Theorem 3.21 of the paper ("Combined complexity of DOLLA FC-Datalog is
PSPACE-complete") for the problem `Problem.IsYes` of `Problem.lean`, as

```lean
def MainStatement : Prop := DescriptiveComplexity.PSPACE.Complete (Spec.wellFormed ⊓ Spec.problem)
```

`MainStatement` is neither proved nor assumed. Everything else is proved without `sorry`
and without new axioms: `encoding_size`, `faithful`, and the fields of `decoding`. The
axioms used are only `propext`, `Classical.choice` and `Quot.sound`.
`scripts/check.sh` prints `CHECK PASSED`.

## Overview

An instance is written as a **string of tokens**. The string is presented as a finite
structure:

* the universe is the set of positions;
* `lt` is the strict order of positions;
* each position carries a **role** (which component of the instance it belongs to) and a
  **kind** (item marker, binary digit, or unary unit).

The vocabulary `Spec.L` is relational. Its symbols (`Spec.Rel`) are:

| symbol | arity | meaning |
|---|---|---|
| `lt` | 2 | position `x` comes before position `y` |
| `role r`, one for each of the 12 roles `r : Spec.Role` | 1 | the token at `x` has role `r` |
| `kind k`, one for each of the 4 kinds `k : Spec.Kind` (`mark`, `b0`, `b1`, `unit`) | 1 | the token at `x` has kind `k` |

A token is a pair `(role, kind)` (`Spec.Tok`).

## Items and their order

The string is a sequence of **items**. An item is a marker token `(r, mark)` followed by
the *body* of a number, made of tokens of the same role `r`. The roles are:

| role | component | number written in |
|---|---|---|
| `sigma` | alphabet size `sigma` | binary |
| `univ` | universe variable `u` | binary |
| `ans` | output relation symbol `Ans` | unary, capped |
| `arity` | one entry of the arity list | unary, capped |
| `head` | head relation symbol of a rule | unary, capped |
| `hvar` | a head variable of a rule | binary |
| `eqv` | left-hand variable `x` of a pattern equation `x ≐ α` | binary |
| `tvar` | a variable of a pattern | binary |
| `tlit` | a letter of a pattern | binary |
| `rel` | relation symbol of a relation atom | unary, capped |
| `rvar` | an argument variable of a relation atom | binary |
| `letter` | a letter of the input word | binary |

The items of an instance (`Spec.items`) come in this order:

```
sigma  univ  ans  arity*  ( head hvar* ( eqv (tvar | tlit)*  |  rel rvar* )* )*  letter*
```

That is: the alphabet size, the universe variable, `Ans`, the arity list in order, the
rules in order, and the letters of the word in order. A rule is its head symbol, its head
arguments, then its body atoms in order. A pattern equation `x ≐ α` is the item of `x`
followed by one item per symbol of `α`, in order. A relation atom `S(y₁, …, yₙ)` is the
item of `S` followed by the items of the `yᵢ`. Lists are written element by element, so
empty lists (an empty word, a rule with no head arguments or no body, an empty pattern)
need no special token. Because every item starts with a marker naming its role, the
sequence of roles determines the nested structure without ambiguity.

## Numbers

* **Binary roles** (alphabet size, variables, letters). A number `v` is written as the
  binary digits of `v + 1` without its leading `1`, least significant digit first, using
  tokens of kind `b0`/`b1` (`Spec.digits`, `Spec.bodyKinds`). `Spec.digits m` is the list
  of the bits of `m` at positions `0, …, ⌊log₂ m⌋ − 1` (`Nat.testBit`). With this choice every
  digit string, including the empty one, denotes exactly one number, so no
  "no leading zero" condition is needed. The number `0` is the marker alone. An item
  has `1 + ⌊log₂(v + 1)⌋` tokens, which is within one of the `1 + bitLen v` that
  `Problem.size` charges for `v`.

  These numbers are written in binary because the size bounds of `Encoding` do not allow
  unary. `Problem.size` counts each of them by its binary length, as `Problem.NOTES.md`
  item 12 says. So a unary run of length `v` could be exponential in the size, which
  violates `card_le`. Capping them is not an option either:
  * variables and letters are names whose distinctness matters;
  * letters are also compared with `sigma`;
  * `sigma` sets the range of words over which local and global determinism quantify
    (`Problem.NOTES.md` item 4).

  So no cap of these numbers is known to preserve the answer, and they are kept exact in
  binary.

* **Unary roles** (relation symbols `Ans`, rule heads and relation-atom symbols, and
  arities). A number `v` is written as `v` tokens of kind `unit`: the marked set of the
  units of the item, whose size is the number. The raw numbers are not polynomially
  bounded in the size either, so the encoder **caps** each of them at
  `B = Problem.size i`: `v` becomes `min v B`. The encoder applies the cap where it
  writes the item (`Spec.itemToksCap` writes `min B v` units). `Spec.serialize_eq` proves
  that the result is the token string of the capped instance `Spec.capInst B i`.
  This cap preserves the answer. The Lean proof is `Spec.isYes_capInst_size`, from
  `Spec.isYes_capInst`, and it rests on three facts:
  * `B ≥ arities.length`, so a relation symbol is a valid index into the arity list
    (`< arities.length`) exactly when its capped value is. An invalid symbol makes
    `WellFormedBoolean`, hence `IsYes`, false both before and after capping. When every
    symbol is valid, capping leaves them unchanged.
  * `B` is larger than every argument list (the head arguments of a rule and the
    arguments of a relation atom), and `B > 0`. So `arity S = some k` with `k` an
    argument count, or with `k = 0` for `Ans`, holds exactly when it holds after capping
    the arities.
  * Apart from `WellFormedBoolean`, nothing in `IsYes` reads the arity list.

  The bound is `B = Problem.size i` and not something smaller. A smaller bound would
  break the lower size bound `le_card`: an arity of value `2^k` contributes about `k` to
  the size, so its unary run must have about `k` tokens.

## Size

`encoding.size = Problem.size` holds by definition (`encoding_size`). The universe of the
encoding of `i` is `Fin (serialize i).length`. The proved bounds are:

* `Problem.size i ≤ 2 * (serialize i).length` (`Spec.size_le_length`);
* `(serialize i).length ≤ 2 * (Problem.size i + 1) ^ 2` (`Spec.length_le_size`).

They are proved item by item from the identity: the sum over the uncapped items of
`1 + bitLen v` is `Problem.size i + 2` (`Spec.weight_items`).

## The problem on structures (`Spec.problem`)

A structure `A` is a yes-instance (`Spec.Holds`) when the following hold:

1. **It spells a token string `t`.** There is a bijection `f : Fin t.length ≃ A` that
   maps the order of positions onto `lt`, such that the element `f k` has exactly the
   role and the kind of `t[k]` (`Spec.Spells`).
2. **The parse of `t` is a yes-instance.** `Spec.parse t = some i` and
   `Problem.IsYes i`.

Isomorphism invariance is immediate: compose `f` with the isomorphism.

`Spec.parse` reads the string from right to left. `Spec.runFrom` is a `List.foldr` of the
one-token step `Spec.step` over the string. At each token it checks:

* `kindOK`: the kind is allowed for the role. Markers are always allowed, units only for
  unary roles, digits only for binary roles.
* `allowed`: the token may be followed by the next token. A non-marker token must be
  followed by the end of the string, by a marker, or by a token of the same role. A
  token followed by a marker of role `n`, or by the end of the string, must satisfy the
  grammar `trans` on roles (table below).

At the end, parsing also requires the first token to be the marker of `sigma`. Every
marker completes an item and records it in the components being built (`Spec.itemUpd`).
On grammatical strings the components assemble into exactly the nesting described above.
`Spec.parse_flatToks_items` proves `parse (flatToks (items j)) = some j` for every
instance `j`. Hence `parse (serialize i) = some (capInst (size i) i)`
(`Spec.parse_serialize`).

The grammar on roles (`Spec.trans r n`: an item of role `r` may be followed by one of
role `n`, or by the end `none`) is:

| `r` | allowed `n` |
|---|---|
| `sigma` | `univ` |
| `univ` | `ans` |
| `ans`, `arity` | end, `arity`, `head`, `letter` |
| `head`, `hvar` | end, `hvar`, `eqv`, `rel`, `head`, `letter` |
| `eqv`, `tvar`, `tlit` | end, `tvar`, `tlit`, `eqv`, `rel`, `head`, `letter` |
| `rel`, `rvar` | end, `rvar`, `eqv`, `rel`, `head`, `letter` |
| `letter` | end, `letter` |

Junk is handled by the definition itself: a structure that is not a token string, or
whose token string does not parse, is a no-instance.

## Well-formedness (`Spec.wfSentence`)

`wfSentence = orderAx ⊓ labelAx ⊓ grammarAx`, a first-order sentence:

* `orderAx`: `lt` is a strict linear order (irreflexive, transitive, total).
* `labelAx`: every element has exactly one role and exactly one kind.
* `grammarAx`: the local conditions the parser checks, read along `lt`:
  * every element carries a token whose kind is allowed for its role (`kindOK`);
  * the `lt`-least element is the marker of `sigma`;
  * the `lt`-greatest element carries a token that may end the string;
  * any two `lt`-consecutive elements (`x < y` with nothing in between) carry tokens
    `a`, `b` with `allowed a (some b)`.

  Each of these is a finite conjunction over the forbidden tokens, or the forbidden
  pairs of tokens.

Because the grammar of item sequences is *local* (whether an item may follow another
depends only on their two roles), these conditions say exactly that the spelled string
parses. Both directions are proved:

* `Spec.enc_wf`: every encoded instance satisfies `wfSentence`.
* `Spec.local_of_grammar` and `Spec.parse_isSome_of_local`, used in
  `Spec.decode_total`: every nonempty well-formed structure spells a string that parses.

Not every well-formed structure is the encoding of an instance. For example, a unary run
can be longer than the size of the instance it parses to, and the encoder never writes
that instance this way. Such a string still parses, to the instance with those exact
values, and `problem` decides it by that instance; `decoding` covers it. Lean does not
prove a description of exactly which well-formed structures are encodings: none is
needed for the statement.

## Encoding (`Spec.encoding`)

* `Univ i = Fin (serialize i).length`.
* `lt` is `<` on positions.
* `role r` and `kind k` read the token at the position (`Spec.encRel`).
* `serialize i = flatToksCap (Problem.size i) (items i)`: the items of `i`, in which
  every unary number `v` is written as `min (Problem.size i) v` units. `Spec.serialize_eq`
  proves that this is the token string `flatToks (items (capInst (Problem.size i) i))`
  of the capped instance.

The encoder is a plain computable definition. `#eval` runs it, for example on an instance
with an arity `1000000`, which comes out capped at the size of the instance.

## Faithfulness (`Spec.faithful`)

For every instance `i`: `IsYes i ↔ (wellFormed ⊓ problem) (encoding of i)`. The proof has
three steps:

1. `enc_wf`: the encoding satisfies `wfSentence`.
2. Any token string spelled by the encoding of `i` is `serialize i` itself. An
   order-preserving bijection between two `Fin` types is the identity on values
   (`Spec.fin_equiv_val`).
3. `serialize i` parses to `capInst (size i) i`, which has the same answer as `i`.

## Decoding (`Spec.decoding`)

`Spec.decode` takes a presented structure (`FinPresentation`) and works as follows:

1. It checks computably (`Spec.PresOK`) that `lt` is a strict linear order and that every
   element has exactly one role and exactly one kind. If not, it returns `none`.
2. It ranks every element by the number of elements before it (`Spec.rank`, a
   bijection `Spec.rankEquiv`).
3. It reads the token of each element (`Spec.label`), lists the tokens in rank order
   (`Spec.tokensOf`), and returns `parse` of this string.

Soundness (`Spec.decode_sound`) follows from `Spec.holds_iff`: on such a structure,
`problem` holds exactly when `parse (tokensOf h)` is a yes-instance. Totality
(`Spec.decode_total`) holds because every nonempty well-formed structure passes the check
and its string parses. So no fallback instance is needed. The decoder is a plain
computable definition. It was run on a presentation of an encoded instance with its
positions in reverse order, and it returned the capped instance.

## Changes from the previous statement

The previous statement was rejected by the lint of the encoder and the decoder
(`previous/REPORT.md`). The vocabulary, the problem on structures (`Spec.problem`,
`Spec.Holds`), the well-formedness sentence, the item order, the number formats and the
cap are unchanged. Only how three definitions compute changed. For each, the old and the
new definition give the same values, so the problem and the encoded strings are the same.

1. **`Spec.digits`** (encoder, flagged for well-founded recursion). It was a recursion on
   `m / 2`. It is now `(List.range (Nat.log 2 m)).map m.testBit`, with no recursion; the
   range is bounded by a bit length. The old recursive equations are proved as
   `Spec.digits_one` and `Spec.digits_add_two`. `Spec.digits_length` now holds for all
   `m`.
2. **`Spec.serialize`** (encoder, flagged because the length of a unary run,
   `List.replicate v`, was a number read from the list of items, so the linter does not
   recognize it as a count). The serializer used to cap the instance first (`capInst`)
   and then write every unary number `v` as `v` units. It now writes the uncapped items
   with `Spec.flatToksCap (Problem.size i)`, and `Spec.itemToksCap B r v` writes
   `min B v` units. That length is a minimum with the size of the instance, which the
   linter recognizes as a count. `Spec.itemToksCap_eq`, `Spec.flatToksCap_eq` and
   `Spec.serialize_eq` prove that the string is the one the previous serializer produced.
   The old `itemToks`/`flatToks` remain, as definitions used in proofs only.
3. **`Spec.runFrom`** (decoder, flagged because the result of the recursive call was
   used under `Option.bind`). It was a structural recursion on the token list. It is now
   `t.foldr (fun x acc => acc.bind (step x)) (some s)`: the same right-to-left run of the
   one-token step. `Spec.runFrom_nil` and `Spec.runFrom_cons` restate the old defining
   equations, so the proofs about the parser are unchanged.

No `Coding.Budget.fix` recursion and no `Spec.Bound` certificate is needed. With these
changes the lint reports no flag on either side.

## Inherited choices

The decision problem itself is the one of `Problem.lean`. Its choices (documented in
`Problem.NOTES.md`) carry over unchanged. In particular, the DOLLA and well-formedness
conditions on the program are part of the yes-instance predicate, and determinism is
quantified over all words over `{0, …, sigma − 1}`.
