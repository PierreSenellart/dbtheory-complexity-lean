# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15, item 2, first sentence, together with the closing
sentence of the theorem, for ⪯^edit-dist-specialization-existence (ten Cate, Kolaitis,
Lutz, *Query Repairs*, ICDT 2025; Theorem 5.17 in the full version). In the library's
terms the statement reads:

    def MainStatement : Prop := DescriptiveComplexity.coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is neither proved nor assumed. Everything else is proved, without `sorry`
and using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview: an instance is a word

`Problem.Instance` is a nested list structure: a CQ (a head list and a list of atoms), then
lists of positive and negative examples, where each example is a list of facts plus a
tuple. All names (relation symbols, variables, values) are natural numbers. The encoding
writes the instance as a **word** over a 7-letter alphabet. The encoded structure is that
word as a finite structure: the universe is the set of positions, `lt` orders the
positions, and each letter has a unary predicate.

### Alphabet (`Spec.Letter`)

| letter | role |
|---|---|
| `start` | first letter of every word |
| `d0`, `d1` | binary digits |
| `num` | precedes each number of a list of numbers: answer variables, tuple values, arguments of an atom or fact |
| `atom` | precedes each atom of the query and each fact of an example |
| `pos` | precedes each positive example |
| `neg` | precedes each negative example |

### Layout (`encInst` and helpers)

```
encInst x   = start · encCQ x.query · (pos · encEx e) for e ∈ x.pos · (neg · encEx e) for e ∈ x.neg
encCQ q     = (num · encNum v) for v ∈ q.head · (atom · encAtom α) for α ∈ q.body
encEx e     = (num · encNum a) for a ∈ e.tuple · (atom · encAtom f) for f ∈ e.facts
encAtom (R, [u₁,…,uₙ]) = encNum R · (num · encNum uᵢ) for each i
encNum n    = binary digits of n, least significant first, no leading zeros (Nat.digits 2 n);
              0 is the empty word
```

Each item is **preceded** by its marker; markers are not used as separators. This keeps an
empty list and a list holding one empty item apart. It also means every word can be read
back by splitting on the markers from the outermost level to the innermost (`split`,
`decNum`, …, `decInst`). Some details of the encoding:

* The order of the lists is kept, and so are repeated entries, exactly as in
  `Problem.Instance`. The word therefore determines the instance:
  `decInst_encInst : decInst (encInst x) = x`, so `encInst` is injective.
* `Problem.Instance` values that fail `Problem.Instance.WellFormed` (wrong arities, a
  repeated answer variable, an unsafe query, tuples of the wrong length) are encoded like
  any other instance. They are no-instances, because `Problem.IsYes` includes
  `WellFormed` (see `Problem.NOTES.md`, item 2). That condition is part of the problem,
  not of the structural well-formedness below. Checking arity consistency needs to compare
  the lengths of argument lists, so it is a semantic matter of the problem, not a
  syntactic property of the encoding.

### Vocabulary (`Spec.L`)

The vocabulary is relational, with these symbols (`Spec.Rel`):

* `lt` (binary): one position comes before another;
* `letter c` (unary, one for each of the 7 letters): the position carries the letter `c`.

The universe of the encoding of `x` is `Fin (encInst x).length`. `lt` is the order of
`Fin`, and `letter c` holds at `i` iff the `i`-th letter is `c`. The relations are computed
by `wordRel (encInst x)`, which is a plain computable `def`.

## Numbers: binary, not unary

The task asks to favor unary encodings of numbers wherever the size bounds allow it. Here
they never do, and capping is not available either:

* **Every number in an instance is a name**: a relation symbol, a variable or a value.
  `Problem.size` counts each one by its binary length `Nat.log 2 n + 1`. A unary encoding
  of the name `n` takes `n` elements. Take a single atom `R(v)` with `v = 2^k`: its size is
  about `k`, but a unary encoding needs `2^k` elements, which violates `card_le` (no
  padding).
* **Capping would change the answer.** Names matter only through equality. Replacing `n`
  by `min n B` merges distinct names above `B`, which changes the instance and in general
  its answer. Also, the instance holds no numeric quantity, such as a count or a bound,
  that could be capped without merging names. The unary distance bound of the paper
  belongs to item 1 (bounded fitting), not to this problem.
* **Binary digits are the honest representation.** Encoding only the equality pattern of
  names, with one element per distinct name, would violate `le_card` (no compression):
  the declared size counts bit lengths, so an instance with a few huge names would sit on
  a universe much smaller than its size. The binary digits are therefore written out as
  positions of the word. For `n ≠ 0` the word of `n` has exactly `Problem.bits n` letters,
  and `0` is written as the empty word.

Least-significant-digit-first is the order of `Nat.digits 2`, and "no leading zeros"
means the last digit is `d1`. With this convention every number has a unique digit word.
That is what lets the well-formedness sentence describe the encodings exactly (see
below).

## Size bounds

`encoding.size` is `Problem.size` by definition, so `encoding_size` holds by `rfl`.
`length_encInst` proves

    Problem.size x ≤ 2 · |encInst x|    and    |encInst x| ≤ 2 · Problem.size x.

The 2s come from two sources:

* each number of a list costs one marker plus its digits, at most twice its bit length
  (bit lengths are ≥ 1);
* the number `0` is written with no digit, one letter fewer than its bit length, and a
  relation symbol has no marker of its own; the marker of the enclosing number or atom
  makes up for both.

Both bounds of `Encoding` are therefore linear (`c = 2`, `d = 1`): `card_le` (no padding)
and `le_card` (no compression).

## The problem on structures (`Spec.problem`)

`problem A` holds iff there is a yes-instance `x` (`Problem.IsYes x`) such that `A` is
isomorphic to the structure of the word `encInst x`. Some properties of this definition:

* Isomorphism invariance is immediate, since isomorphisms compose.
* The definition is unambiguous because word structures are rigid. If two words have
  isomorphic structures, the isomorphism respects the linear order `lt` on `Fin`, so it is
  the identity on positions. It also respects letters, so the words are equal
  (`word_eq_of_equiv`). Together with the injectivity of `encInst`, the encoding of `x`
  is isomorphic to the encoding of `y` only when `x = y` (`problem_word_encInst`).
* The edit-distance semantics (cores, renamings, containment over all databases,
  quantification over all CQs) is not redefined on structures. It is used exactly as
  `Problem.lean` defines it.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence, the conjunction of nine clauses:

1. `wfIrrefl`, `wfTrans`, `wfTotal`: `lt` is a strict linear order.
2. `wfSome`, `wfOne`: each position carries exactly one letter.
3. `wfStart`: a position carries `start` iff it is the first position.
4. `wfAdj`: consecutive positions carry letters allowed by `ok`. "Consecutive" is
   first-order: `lt(x, y)` and there is no `z` between them. `ok c c'` fails exactly when
   any of the following holds:
   * `c'` is `start`;
   * `c` is `start`, `pos` or `neg` and `c'` is a digit, so a CQ or example never begins
     with a stray digit;
   * `c` is `d0` and `c'` is not a digit, so a number never ends in `d0`.
5. `wfLast`: the last position does not carry `d0`.
6. `wfPosNeg`: every `pos` comes before every `neg`.

`wellFormed` is `DecisionProblem.ofSentence wfSentence`, as required. Two facts are proved
about it:

* **Every encoding is well-formed** (`wellFormed_word_encInst`, through `wfWord_encInst`).
* **Only encodings are well-formed:** `wellFormed_iff` states that a nonempty finite
  structure satisfies `wfSentence` iff it is isomorphic to `encoding.Univ x` for some
  instance `x`. The core of this is `encInst_decInst`: a nonempty word satisfying the
  clauses is the word of the instance it is read as.

So `wellFormed ⊓ problem` holds exactly on the structures isomorphic to the encoding of a
yes-instance. The empty structure satisfies `wfSentence` vacuously. It is not an encoding,
because every word begins with `start`. As everywhere in the library, decodings and
reductions concern nonempty structures only.

## Faithfulness (`Spec.faithful`)

`encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)` is proved in three steps:

1. Transport along the identity isomorphism `univEquiv` from `encoding.Univ x` to the word
   structure.
2. Use well-formedness of encodings.
3. Use `problem_word_encInst`.

## Decoding (`Spec.decoding`)

The decoder `decode : FinPresentation L → Option Problem.Instance` is computable:

1. **Ranks.** The rank of an element is the number of elements `lt`-before it.
2. **Word.** `wordOf S` lists, for ranks `0, …, card − 1`, the letter of an element of
   that rank.
3. **Check.** `rankCheck S` verifies three things by finite enumeration:
   * the ranks are distinct and below the cardinality;
   * `lt` holds iff the ranks are ordered;
   * every letter predicate agrees with `wordOf S` at the rank.
   
   When the check passes, the ranks form an isomorphism onto the word structure
   (`rankEquiv`).
4. **Output.** `decode` returns `some (decInst (wordOf S))` if the check passes and
   `encInst (decInst (wordOf S)) = wordOf S`, and `none` otherwise.

The two proof obligations:

* **Soundness:** the presented structure is isomorphic to the encoding of the decoded
  instance.
* **Totality:** a nonempty well-formed presentation passes the check, which follows from
  the order and letter clauses. Its word is the word of an instance, by
  `encInst_decInst`.

## Choices, summarized

* **Strings as structures.** A linear order on positions plus one unary predicate per
  letter is the standard representation of strings. The order is a relation of the
  structure, not something added by the complexity classes.
* **Markers precede items.** This makes empty lists unambiguous.
* **Separate markers.** `pos` and `neg` are distinct, and the examples are grouped (all
  positive, then all negative), which mirrors the two lists of `Problem.Instance`.
* **Numbers in binary, least significant digit first, no leading zeros, `0` as the empty
  word.** This matches `Problem.bits` and gives every number a unique word. No number is
  written in unary or capped (see above).
* **`problem` via isomorphism to an encoding.** This avoids redefining the edit-distance
  semantics on structures. It is sound because word structures are rigid and the encoding
  is injective.
* **Exact well-formedness.** `wfSentence` defines exactly the encodings up to isomorphism
  (`wellFormed_iff`), so `wellFormed ⊓ problem` contains no junk convention.
* **Executability.** The encoder (`wordRel (encInst x)`) and the decoder (`decode`) are
  plain `def`s. They were also run on sample instances outside the file:
  * the decoder recovers an instance from its encoding presented with the order
    reversed;
  * it returns `none` on a two-element structure whose positions both carry `start`.
