# Notes on `Spec.lean`

`Spec.lean` states the claim of Theorem 5.15(3) of ten Cate, Kolaitis and Lutz, *Query Repairs*
(ICDT 2025). The claim is taken with the closing sentence of the theorem, for generalizations:
`⪯^edit-dist`-generalization-verification (`Problem.IsYes`) is `Π^p_2`-hard and in `Σ^p_3`.
It becomes `MainStatement`, about the problem `Spec.wellFormed ⊓ Spec.problem` on finite
structures of the vocabulary `Spec.L`. `MainStatement` is neither proved nor assumed. Everything
else is proved, with no `sorry` and no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

## Changes from the previous statement

The lint of the encoder and of the decoder rejected the previous statement
(`previous/Spec.lean`) for one reason only, in the decoder. `Spec.build` read the string with
`List.foldl step []`. Its step updated the last block read so far through `Spec.mapLast`, a
function that rebuilds the list. So the growing accumulator was used under an operation that
does not just add to its size. The linter flagged nothing in the encoder.

The only change to the definitions used by the decoder is how the string is parsed.
`Spec.decode` now reads the instance with `Spec.ofBlocks (Spec.readBlocks (readString S))`
instead of `Spec.ofBlocks (Spec.build (readString S))`. The new parser is in the section
"Reading a string back: the parser":

* `Spec.segments p l` is a plain structural recursion. For every element `a` of `l` with
  `p a`, it returns `a` together with the elements that follow it up to the next element
  satisfying `p` (`List.takeWhile`). Its recursive call is on the tail, one per path, and its
  result is used once, under `::`. The linter accepts it as it is.
* `Spec.readNum` reads one number. It starts from the leading digit and folds the further
  digits into a `ℕ` accumulator with `bump b v = 2 * v + b.toNat`, which only adds to the
  accumulator and multiplies it by a constant.
* `Spec.readNums` cuts a block body at its leading digits (`Tok.isLead`), giving its numbers
  with their places.
* `Spec.readBlock` makes a block from its numbers. The tuple is the numbers at place `tup`
  before the first relation symbol. The atoms are the segments opened by the relation symbols.
* `Spec.readBlocks` cuts the whole string at its heads (`Tok.isHead`) and reads each block.

The new theorem `Spec.ofBlocks_readBlocks_serialize` proves that this parser reads the encoding
of every instance back to that instance. Its auxiliary lemmas are `Spec.segments_flatMap`,
`Spec.readBlock_blockBody` and `Spec.readBlocks_blocksToks`. `Spec.decode_total` uses it in
place of the equation for `build`.

`Spec.build` and its lemmas are kept, for the proofs only. They give the characterization
`Spec.exists_of_valid` / `Spec.valid_iff`: every string that satisfies the local constraints is
the encoding of an instance. The decoder no longer computes with `build`. `Spec.decode_sound`
is unchanged, since soundness still comes from the isomorphism test `Spec.check`.

Neither `Coding.Budget` nor a size certificate (`Spec.Bound`) is needed. The following are all
unchanged:

* the vocabulary `Spec.L`;
* the problem `Spec.problem`;
* the sentence `Spec.wfSentence` and `Spec.wellFormed`;
* the token alphabet, the string encoding and the encoder;
* the steps of the decoder other than parsing;
* `MainStatement`.

## The encoding: an instance as a string

An instance is encoded by a string over a finite alphabet of tokens (`Spec.Tok`, 52 tokens).
The structure has the positions of the string as its universe. On it there is a strict linear
order and one unary predicate per token.

### Blocks

`Problem.Instance` is cut into *blocks* (`Spec.toBlocks`). Each block is a pair of a tuple of
numbers and a list of atoms:

| block | kind (`Spec.Kind`) | tuple | atoms |
|---|---|---|---|
| the query `q` | `query` | answer variables | body atoms |
| each positive example `(I, a)`, in order | `pos` | the tuple `a` | the facts of `I` |
| each negative example `(I, a)`, in order | `neg` | the tuple `a` | the facts of `I` |
| the candidate `q'` | `cand` | answer variables | body atoms |

The blocks always come in the order query, positive examples, negative examples, candidate.

A block of kind `k` is written as the token `head k`, then the numbers of its tuple, then its
atoms (`Spec.blockToks`). An atom is written as its relation symbol, then its arguments
(`Spec.atomToks`). A CQ and a data example have the same shape, so they are written the same
way. In a data example the tuple comes before the facts, even though `Problem.DataExample`
lists the facts first. This keeps a single format for all blocks.

### Numbers

Relation symbols, variables and values are natural numbers. `Problem.size` counts each of them
by the length of its binary representation (`Problem.numSize`). Each one is therefore written in
binary, most significant digit first, with one token per digit (`Spec.numToks`):

* `0` is the single token `lead k c false`;
* `n ≥ 1` is `lead k c true` (the leading digit `1`), followed by one token `bit k c b` for each
  further digit `b` (`Spec.binDigits`).

`Spec.binDigits n` is defined without recursion of its own, as `(Nat.bits n).reverse.tail`.
`Nat.bits n` lists the binary digits of `n` least significant first, and it ends with the
leading `1` when `n ≥ 1`. Reversing that list and dropping its first entry gives the digits
after the leading `1`, most significant first. `Spec.binDigits_eq` proves that this
definition satisfies
`binDigits n = if n < 2 then [] else binDigits (n / 2) ++ [n % 2 == 1]`.

This uses exactly `numSize n` tokens (`Spec.length_numToks`). The representation is canonical:
it has no leading zeros, and `0` is never followed by a digit.

Every number token carries two tags:

* the kind `k` of its block;
* the place `c` of the number in the block (`Spec.Ctx`): `tup` (tuple), `sym` (relation symbol
  of an atom) or `arg` (argument of an atom).

A number ends where the next `lead` or `head` token begins, and so does an atom. An atom ends
at the next `sym` number. The tags are what make the well-formedness condition below *local*:
whether a token may follow another one depends on those two tokens only.

**Unary or binary.** The only numbers in an instance are these identifiers. Arities, numbers of
atoms and numbers of examples are lengths of lists, and they are represented by the list
structure itself, not as numbers. Unary is not possible for the identifiers. An instance whose
only variable is `2^m` has size `Θ(m)`, but its unary encoding would have `2^m` elements,
breaking the no-padding bound `card_le`. Capping is not applicable either. Identifiers matter
only up to equality, and replacing them by their minimum with a bound can merge distinct
identifiers and change the answer. So every number is written in binary.

**Duplicates and order.** Lists are written in order, duplicates included: body atoms, facts,
examples, and arguments. This matches `Problem.Instance`, which is lists, and `Problem.size`,
which counts every entry. The encoding is injective on `Problem.Instance`
(`Spec.serialize_injective`), and isomorphic encoded structures come from equal instances
(`Spec.eq_of_iso`).

### The vocabulary and the structure

`Spec.L` is relational and has two kinds of symbols (`Spec.Rel`):

* `lt`, binary: the order of positions in the string;
* `tok t`, unary, one for each token `t`: the position carries `t`.

The encoder `Spec.encRelBool` is a plain computable function. On `Fin (serialize x).length` it
decides `lt` as `<` and `tok t` as "the token at this position is `t`". The bundled
`Spec.encoding` has `size := Problem.size`, so `encoding_size` holds by `rfl`.

### Size bounds

Write `len` for the number of elements, i.e. the length of the string. Then:

* `len` is the sum of `numSize` over all numbers, plus the number of blocks;
* `Problem.size` is the same sum, plus 2 per block, plus 2 per atom. Each block is a CQ or an
  example, and `cqSize` and `exampleSize` both agree with `Spec.blockSize`.

Every block contributes at least its head, and every atom at least one token. Hence
`len ≤ size ≤ 3 · len` (`Spec.length_serialize_le`, `Spec.size_le_length_serialize`). Both
bounds of `Encoding` are linear.

## Well-formedness

`Spec.wfSentence` is a single first-order sentence. It is the conjunction of:

1. `lt` is irreflexive, transitive and total;
2. every element carries exactly one token;
3. the `lt`-minimal element carries `head query`;
4. for every pair of `lt`-consecutive elements `x`, `y`, the pair of their tokens is allowed:
   `Spec.allowed`, a finite table, written as a finite disjunction over the allowed pairs;
5. the `lt`-maximal element carries a token of the candidate block (`Spec.final`).

`Spec.allowed a t` depends only on the *phase* reached after `a` (`Spec.phase`):

* just after a `head k`;
* or inside a number at place `c` of a block of kind `k`, which is *open* if more digits may
  follow.

The allowed successions (`Spec.allowedP`) are:

* blocks follow the kind order `query → pos* → neg* → cand` (`Spec.kindNext`);
* inside a block, the tuple comes first, then the atoms, each atom being a symbol followed by
  its arguments (`Spec.ctxNext`, and a `head` may only be followed by a `tup` or `sym` number);
* a `bit` continues the number in progress, with the same kind and place, and only after a
  nonzero leading digit.

**Exactness.** The strings satisfying 3–5 (`Spec.Valid`) are exactly the encodings of
instances (`Spec.valid_iff`). In one direction, every encoding satisfies them
(`Spec.valid_serialize`). In the other, the builder `Spec.build` reads any valid string back
into blocks, and `Spec.ofBlocks` turns the blocks into an instance whose encoding is that
string (`Spec.exists_of_valid`). Together with `Spec.wfProp_iff`, `Spec.wellFormed_encoding`,
`Spec.decode_total` and `Spec.iso_of_check`, this gives the following. The nonempty finite
structures satisfying `wfSentence` are exactly those isomorphic to the encoding of some
instance. The empty structure also satisfies `wfSentence`, vacuously. No instance has an empty
encoding, since an encoding always contains at least the two heads `head query` and
`head cand`.

`wfSentence` only checks the syntax of the representation. The paper's standing assumptions on
inputs (single arity per relation symbol, examples of the arity of `q`, `q` and `q'` in the
query language) are part of `Problem.IsYes`, as `Problem.WellFormed` and `Problem.InLanguage`
(see `Problem.NOTES.md`). An encoded instance that violates them is a well-formed structure
and a no-instance.

## The problem on structures

`Spec.problem A` holds when `A` is isomorphic to `encoding.Univ x` for some `x` with
`Problem.IsYes x`. Isomorphism invariance holds because isomorphisms compose. Every
well-formed nonempty structure is isomorphic to the encoding of exactly one instance (the
exactness above and `Spec.eq_of_iso`). So on well-formed structures, `problem` is the
concrete problem read through the encoding, and `wellFormed ⊓ problem` is determined by the
encoding: it is the class of finite structures isomorphic to encodings of yes-instances. Any
other faithful definition of the problem would agree with `problem` on well-formed
structures. On structures that do not encode an instance, `problem` is false, so
`wellFormed ⊓ problem` and `problem` coincide on all nonempty structures.

`Spec.faithful`: for every instance `x`,
`Problem.IsYes x ↔ (wellFormed ⊓ problem) (encoding.Univ x)`. It follows from
`Spec.wellFormed_encoding` and `Spec.eq_of_iso`.

## The decoder

`Spec.decode : FinPresentation Spec.L → Option Problem.Instance` is computable:

1. `Spec.tokOf`: the token of each element, the first `t` in the explicit list `Spec.allToks`
   with `tok t`;
2. `Spec.rank`: the rank of each element, i.e. the number of elements `lt`-below it;
3. `Spec.readString`: the string whose `i`-th token is the token of the element of rank `i`;
4. `Spec.readBlocks` and `Spec.ofBlocks`: the instance parsed from that string. The string is
   cut into blocks at the heads, each block body into numbers at the leading digits, and the
   numbers of a block into its tuple and its atoms at the relation symbols. Each number is
   accumulated digit by digit, `v ↦ 2v + b`;
5. `Spec.check`: a Boolean test that `rank` is an isomorphism from the presented structure onto
   the encoding of that instance. It checks the length, that ranks are in range and injective,
   that `lt` matches the order of ranks, and that the tokens match.

The decoder returns the instance if the check passes, and `none` otherwise. It is *sound*
(`Spec.decode_sound`): a returned instance comes with an isomorphism, so it is equidecided
with the structure. It is *total* on nonempty well-formed structures (`Spec.decode_total`):
there `lt` is a linear order, so `rank` is an order isomorphism onto the positions; the string
read is valid, hence the encoding of some instance (`Spec.exists_of_valid`); the parser reads
it back to that instance (`Spec.ofBlocks_readBlocks_serialize`); and the check passes.

The encoder and the decoder were also run (`#eval`, outside the delivered files) on a small
instance with two negative examples, a zero identifier and repeated arguments. Decoding its
encoding gave back that instance, both as it is and with the positions reversed. A structure
where `rank` is not injective was rejected.

## Choices, summarized

* A string encoding (the "usual encoding length" of `Problem.size`), with a linear order on
  positions as part of the structure.
* Numbers in binary, most significant digit first, canonical, one element per digit. Binary is
  forced by the size bounds; capping is not applicable.
* Tokens tagged with block kind and place, so that well-formedness is a local, first-order
  condition on consecutive tokens.
* Fixed block order: query, positive examples, negative examples, candidate. Within a block:
  tuple, then atoms. For data examples this is the tuple before the facts.
* Lists encoded in order with duplicates, matching `Problem.Instance` and `Problem.size`.
* `problem`: being isomorphic to the encoding of a yes-instance. `wellFormed`: the exact
  first-order description of the encodings (plus the empty structure).
* Decoder: read along `lt`, parse by cutting at heads, leading digits and relation symbols,
  verify the isomorphism; `none` on junk. Every recursion in it is structural or a fold
  with a numeric accumulator, so the linter accepts it with no budget and no size certificate.
