# Notes on `Spec.lean` (#ADORNMENTS, Theorem 5.11)

`Spec.lean` states Theorem 5.11 of the paper as

    def MainStatement : Prop :=
      DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)

This means #ADORNMENTS, read on the finite structures that encode instances, is #P-hard under
the library's one-call reductions. The statement is not proved and not assumed. Everything
else is proved, with no `sorry` and no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

## The encoding: an instance is a word, and the word is a structure

An instance `(Π, q)` of `Problem.Instance` is serialized as a word over six letters:
four markers `rule`, `atom`, `var`, `const`, and two binary digits `zero`, `one`.

Write `bin(n)` for the binary representation of `n`: most significant digit first, no
leading zeros, and `bin(0) = zero`. Its length is `Problem.bitLength n = Nat.log2 n + 1`.

| object | word |
|---|---|
| instance `(Π, q)` | `bin(q)`, then the words of the rules of `Π`, in list order |
| rule `h ← b₁, …, bₘ` | `rule`, then the words of `h, b₁, …, bₘ`, in list order |
| atom `p(t₁, …, tₐ)` | `atom bin(p)`, then the words of `t₁, …, tₐ`, in list order |
| term `var v` / `const c` | `var bin(v)` / `const bin(c)` |

The word is presented as a structure over the vocabulary `L`:
- one binary symbol `lt`;
- one unary symbol per letter (`Rel.letter ℓ`).

The universe of `encoding.Univ I` is `Fin (word I).length`, the positions of the word.
`lt` is the strict order of positions, and position `k` carries letter `(word I)[k]`.
`encoding.relBool` computes exactly this, as a plain computable `def`.

### Size

The word has exactly `Problem.size I` letters (`length_word`). Each unit of
`Problem.size` becomes one letter:
- the `1 +` of a term, an atom or a rule is its marker letter (`var`/`const`, `atom`, `rule`);
- each `bitLength` is the digits of the corresponding number.

`q` has no marker: its digits come first, and they end at the first marker. So
`Nat.card (encoding.Univ I) = Problem.size I`, and both `card_le` and `le_card` are linear
bounds with constant 1. `encoding.size` is `Problem.size` by definition, so
`encoding_size` is `rfl`.

### Why every number is written in binary (no unary encoding, no capping)

The numbers in an instance are predicate symbols, variable indices, constant indices and
`q`. `Problem.size` charges each of them its binary length. A unary encoding of a number
`n` needs `n` elements, which can be exponential in `Problem.size`, so it would violate
`card_le`. So every number is written in binary.

Capping a number at a polynomial bound would merge distinct names, and that can change the
count. So no capping is done either: all numbers are kept exactly. As a result the encoding
loses nothing: `parse (word I) = I` (`parse_word`).

### Lists keep their order

Rules, body atoms and terms are written in list order, and `parse` restores the exact lists.
`Problem.count` is computed on the program as a list. For example, IDB body atoms are taken
in order of occurrence and renamed apart by position. With the exact lists restored, the
encoded structure has exactly the count of `I`, and nothing about how `Problem.count`
depends on these orders needs to be known.

## Well-formedness: `wfSentence`

`wfSentence` is a first-order sentence over `L`. `realize_wfSentence` proves that it means
`WF SLt SLet`. Let *successor*, *first* and *marker* be the evident first-order notions
defined from `lt` and the letters (`succF`, `firstF`, `markerF`). The sentence is the
conjunction of:

1. the universe is nonempty;
2. `lt` is irreflexive, transitive and total (a strict linear order);
3. every element carries exactly one letter;
4. the first element carries a digit, so `bin(q)` is nonempty;
5. every `rule` is immediately followed by an `atom` (every rule has a head);
6. every `atom`, `var` and `const` is immediately followed by a digit (its number is
   nonempty);
7. a `zero` that starts a number (it is first, or its predecessor is a marker) is not
   followed by a digit (no leading zeros);
8. the first marker, if any, is a `rule` (what follows `bin(q)` is a sequence of rules).

Together these say: a finite linear order whose word is `bin(q)` followed by a sequence of
blocks `rule (atom bin(·) ((var|const) bin(·))*)+`, with every number written without
leading zeros. This is exactly the set of words `word I`:
- After a `rule` comes an `atom`.
- After a complete atom or term may come a term, a new body atom, a new rule, or the end.
- Without leading zeros, every block of digits is `bin(n)` for exactly one `n`.

What is proved in Lean:
- every encoded structure satisfies `wfSentence` (`enc_wf`). The proof goes through an
  automaton (`St`, `delta`, `run`) for the grammar above: `run_word` shows it accepts
  `word I`, and `wf_of_run` shows every accepted word satisfies `WF`;
- the decoder accepts every well-formed structure (`decode_total`).

The converse was not proved in Lean: that a well-formed structure is isomorphic to some
`encoding.Univ I`. It was checked exhaustively by running the computable code. For each of
the 335,923 words over the six letters of length at most 7 (presented with the standard
order), the decoder's well-formedness check `wfB` is true exactly when `word (parse w) = w`,
i.e. exactly when `w` is the word of some instance. On those words, `wordOf` recovers `w`.
The decoder was also run on a presentation of an encoded instance whose order is reversed
with respect to the element indices, and it returned the original instance.

Words are not required to encode a *valid* instance (safe rules, consistent arities, `q` an
IDB predicate). `Problem.count` itself returns 0 on invalid instances
(`Problem.Instance.valid`). Every syntactically well-formed instance is therefore a legitimate
input, and its count is the concrete one. So the sentence does not cut out invalid
instances: they are instances of `Problem.Instance`, with count 0.

## The problem on structures: `problem`

`problem` reads a word off any `L`-structure `A` (`wordAbs A`), parses it, and returns
`Problem.count` of the result:
- the word has length `Nat.card A`;
- the letter at index `k` is the letter carried by an element with exactly `k` elements
  below it in `lt` (its rank).

The letter is chosen by `pickB`, which takes the first letter in a fixed order that some
element of rank `k` carries. This choice is canonical, so `wordAbs` is invariant under
isomorphism for *every* structure, with no condition on `lt` (`wordAbs_iso`). On non-well-formed
structures `problem` returns some count, but `problem.restrict wfSentence` sets it to 0
there, and only the restricted problem appears in `MainStatement`.

`faithful` holds because, on an encoded instance:
- `wfSentence` holds (`enc_wf`);
- the rank of position `k` is `k`, so `wordAbs (encoding.Univ I) = word I` (`wordAbs_enc`);
- `parse (word I) = I` (`parse_word`).

## The decoding: `decoding`

`decode S` works on a presented structure `S : FinPresentation L`:
1. It checks `WF` on `S` by brute force over `Fin S.card` (`wfB`, a `decide`). By
   `realize_wfSentence` this is exactly `wfSentence`.
2. If the check fails, it returns `none`.
3. Otherwise it computes the rank of each element by counting the elements below it
   (`rankP`), reads the word (`wordOf`, the computable counterpart of `wordAbs`), and returns
   `parse` of it.

`wordOf_eq` proves `wordOf S = wordAbs (Fin S.card)`. Therefore:
- `sound`: the decoded instance has count `problem (Fin S.card)`;
- `total`: `decode` returns an instance on every well-formed presentation.

Both `encoding.relBool` and `decode` are computable `def`s. The check script compiles them.

## Other choices

- **Ordered vocabulary.** The word structure needs an order on positions. It is a symbol of
  `L`, and the sentence checks that it is a strict linear order. One-call reductions in the
  library are ordered (`≤ᶜ[≤]`), so a reduction may define this order from the order on its
  source.
- **`parse` is total.** `parse` reads every word as some instance. It reads from right to left,
  attaching digits to the next marker on their left. A leading `rule` with no atom gives the
  placeholder rule `0() ←`. This only matters on words that are not well-formed, which the
  decoder rejects and the restriction sends to 0.
- **Letters in the vocabulary** are one unary symbol per letter, not a binary encoding of the
  alphabet. "Exactly one letter per element" is part of `wfSentence`.
- **Sentences are `noncomputable`**, because `Formula.iSup`/`iInf` are, and so is
  `wellFormed`. Only the encoder and the decoder have to be computable, and they do not use
  the sentence: the decoder checks the equivalent `WF` directly.
