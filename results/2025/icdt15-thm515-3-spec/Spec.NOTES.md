# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15(3) of the paper, with the closing sentence of the theorem,
for ⪯^edit-dist-specialization-verification (`Problem.IsYes`): membership in Σ^p_3 and
Π^p_2-hardness of `Spec.wellFormed ⊓ Spec.problem`. `MainStatement` is stated, neither
proved nor assumed. Everything else (round trip, size bounds, faithfulness, decoding) is
proved without `sorry` and without axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

## Overview: an instance is written as a word, and the word is a structure

An instance is written as a word over a seven-letter alphabet. That word is presented
as a finite structure whose elements are its positions. This is the input string of the
problem, made relational. Equality of names is never precomputed: the names stay in the
structure as binary digits.

| Lean | Role |
|---|---|
| `Sym` | the alphabet: `b0`, `b1` (binary digits), `s0`–`s4` (terminators) |
| `bits`, `numOf` | a number in binary (least significant digit first), and back |
| `term`, `unterm` | a list of items each followed by a terminator, and cutting a word at a terminator |
| `wNums`, `wAtom`, `wAtoms`, `wCQ`, `wEx`, `wExs`, `word` | writing an instance |
| `pNums`, `pAtom`, `pAtoms`, `pCQ`, `pEx`, `pExs`, `parse` | reading any word as an instance |
| `parse_word` | `parse (word x) = x` |
| `L` (`fo_language`, symbols `slLt`, `slOne`, `slSep0`–`slSep4`) | the vocabulary |
| `Lt`, `One`, `Sep0`–`Sep4`, `SymAt`, `Spells` | reading a structure as a word |
| `WF`, `wfSentence`, `realize_wfSentence`, `wellFormed` | well-formedness |
| `problem` | the decision problem on structures |
| `encRel`, `encoding`, `encoding_size`, `faithful` | the encoding and its faithfulness |
| `ltB`, `symB`, `amoB`, `wfB`, `sortB`, `wordB`, `decode`, `decoding` | the computable decoding |

## The word of an instance

Each level of nesting of `Problem.Instance` has its own terminator:

* a **number** `n` (a relation name, a variable or a value) is written as its binary
  digits, least significant first and without leading zeros (`bits 0 = []`), followed by
  `s0`;
* an **atom** `R(u₁, …, uₖ)` (a body atom or a fact) is the list of numbers
  `R, u₁, …, uₖ`, followed by `s1`. Its arity is the number of arguments, so a relation
  symbol (name with arity, `Problem.Atom.sig`) is fully represented;
* a **CQ** is two sections, each followed by `s2`: the head (a list of numbers), then the
  body (a list of atoms);
* a **data example** is two sections, each followed by `s2`: the facts (a list of atoms),
  then the tuple (a list of numbers). The whole example is followed by `s3`;
* an **instance** is four parts, each followed by `s4`: the query `q`, the positive
  examples `E⁺`, the negative examples `E⁻`, and the candidate `q'`.

So `word x = Q s4 P s4 N s4 C s4`, where `Q = wCQ q`, `P = wExs E⁺`, `N = wExs E⁻` and
`C = wCQ q'`.

Lists keep their order and their duplicates. This matters for the head and the argument
lists, whose order is semantic. It also keeps the size of the universe in line with
`Problem.size`, which counts every list entry, duplicates included.

## The reader is total

`parse` reads *every* word as an instance. Cutting at a terminator takes the items it
terminates and drops whatever follows the last terminator. The following conventions apply
only to words that are not written by `word`:

* inside a number, every letter other than `b1` is the digit 0;
* a missing section or part is empty (`getD … []`);
* sections or parts beyond the expected two or four are ignored;
* an atom with no number at all reads as `⟨0, []⟩`.

`parse_word` proves that reading inverts writing. The proof uses the *rank* of letters
(digits 0, `s0` 1, …, `s4` 5): a level-`k` item contains only letters of lower rank than
its terminator, so cutting at that terminator recovers the items
(`List.splitOn_append_cons_self_of_not_mem`).

## The vocabulary `Spec.L`

It is declared with the library's `fo_language`, and has seven symbols:

* `lt : 2`: the order of the positions;
* `one : 1` and `sep0 … sep4 : 1`: the position carries `b1`, `s0`, …, `s4`.

A position on which none of the six unary predicates holds carries `b0`. Because the
default letter is a digit 0, no seventh predicate is needed.

## Reading a structure, and the problem

`SymAt x s` says that position `x` carries exactly the letter `s`: the predicate of `s`
holds at `x` and the other five do not. `Spells A w` says that there is a bijection
`f : Fin w.length → A` such that `i < j ↔ Lt (f i) (f j)`, and that `f i` carries exactly
`w[i]`. A structure spells at most one word (`spells_unique`). This follows from the
uniqueness of strictly monotone self-maps of `Fin n` and the uniqueness of a carried letter.

`problem A := ∃ w, Spells A w ∧ Problem.IsYes (parse w)`. Isomorphism invariance holds by
transporting the bijection (`spells_equiv`). A structure that spells no word (for
example, one whose `lt` is not a linear order, or one with a position carrying two letters)
is a no-instance.

## Well-formedness

`wfSentence` is the first-order sentence below. `realize_wfSentence` relates it to `WF`:

* `lt` is irreflexive, transitive and total (`lt(x, y) ∨ x = y ∨ lt(y, x)`). It is
  therefore a strict linear order;
* no position carries two letters: for each pair of the six unary predicates, they do not
  both hold.

On a finite nonempty structure, `WF` is exactly what spelling a word requires.
`spells_wordB` shows that a well-formed presented structure spells the word read by the
decoder. Conversely, spelling forces a strict linear order and at most one letter per
position. This converse follows directly from the definitions, but it is not stated in
Lean because nothing uses it. Since `parse` is total, every word denotes an instance, so the well-formed
structures are exactly the structures that represent instances. There is no grammar
condition on the word. Such a condition would be the only alternative, and it would merely
move the junk conventions of `parse` into the sentence.

## Numbers: binary, neither unary nor capped

Every number of this problem is a *name*: a relation name, a variable of `q` or `q'`, or
a value of an example. `Problem.size` counts each name by its binary length `bitLen`.

* **Unary would break `card_le`.** A single name `2^m` contributes `m + 2` to the size,
  but its unary representation needs `2^m` elements.
* **Capping would change the answer.** The semantics compares names for equality (atoms
  against facts, variables within a query, relation names across the input). Replacing
  `n` by `min(n, B)` merges all names above `B`.
* **Renaming would break `le_card`.** Writing the names as small identifiers instead of
  their digits would drop the `bitLen` contributions from the universe.

So numbers are written in binary, one position per digit, least significant digit first.
`bits n` is not a recursion: it lists, for `i` in `List.range (Nat.size n)`, the letter
`b1` or `b0` according to `Nat.testBit n i`. `bits_eq` gives its unfolding (no digits for
`0`; otherwise the parity of `n`, then the digits of `n / 2`), which the proofs use.
Reading back, `numOf`, is a structural recursion on the list of digits. No number is written in
unary: the problem has no numeric parameter, such as a distance bound, and its arities and
tuple lengths are list lengths, represented one position per entry.

## The encoding and its size bounds

`encoding.Univ x = Fin (word x).length`. `encRel` decides `lt` as `<` on positions, and
each unary predicate as equality of the letter at the position with its letter.
`encoding.size = Problem.size` holds by definition (`encoding_size`, `rfl`). The bounds
are linear (`length_word`):

* `(word x).length ≤ 8 · (Problem.size x + 1)` gives `card_le`;
* `Problem.size x ≤ 2 · ((word x).length + 1)` gives `le_card`.

Both follow from the fact that a number takes `|bits n| + 1` positions, with
`|bits n| ≤ bitLen n ≤ |bits n| + 1` (`length_bits`). Every unit `1 +` of `Problem.size`
(per atom, per example, per instance) is matched by a terminator, and vice versa.

## Faithfulness

`faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`. The encoded structure
spells `word x`, with the identity as bijection (`spells_encoding`), and is well-formed
(`wf_encoding`). By uniqueness of the spelled word, `problem` holds on it exactly when
`IsYes (parse (word x))`, which is `IsYes x` by `parse_word`.

## The decoding

`decode S` first checks well-formedness as a computation: `wfB`, equivalent to `WF` by
`wfB_iff`. If it holds, `decode` does the following:

1. it sorts the positions along `lt`: `sortB`, a `List.mergeSort` of `List.finRange` with
   comparison `lt ∨ =`;
2. it reads the letter at each position (`symB`);
3. it returns `some (parse (wordB S))`.

Otherwise it returns `none`.

* `sound`: if `decode S = some x`, then `S` spells `wordB S` (`spells_wordB`), so
  `problem` holds on `S` iff `IsYes (parse (wordB S)) = IsYes x`.
* `total`: well-formed presentations pass `wfB`, so `decode` returns `some`.

The encoder (`encRel`, through `encoding.relBool`) and the decoder (`decode`) are
computable definitions, and the linter of `scripts/CodingLint.lean` accepts both without a
flag. Their only recursion is the structural one of `numOf`, which the linter accepts on
its own. No budgeted recursion (`Coding.Budget.fix`) and no size certificate
(`Spec.Bound`) is needed. The `#guard`s at the end of `Spec.lean` run them on a small
instance. They check that decoding the encoded structure gives the instance back, also
after the positions are renumbered in reverse, which is a different but isomorphic
presentation.

## What the formal statement covers

* The statement concerns the problem exactly as `Problem.lean` defines it (see
  `Problem.NOTES.md`). Inputs that are not well-formed in the sense of
  `Problem.WellFormed` (for instance, inconsistent arities or unsafe queries) remain
  concrete no-instances. They are encoded like any other instance.
* On structures, the problem is `wellFormed ⊓ problem`. Membership and hardness are both
  stated for this restricted problem, as `MainStatement` requires.

## Changes from the previous statement

The previous statement (`previous/`) was rejected by the linter for one item: the encoder's
`bits` was defined by well-founded recursion (`bits n = digit :: bits (n / 2)`, with a
`decreasing_by` proof). `bits` is now defined without recursion, from `Nat.size` and
`Nat.testBit` (see "Numbers" above). It returns the same list as before, and the old
defining equation is now the theorem `bits_eq`. The proofs that unfolded `bits` use
`bits_eq` instead.

Nothing else changed. The vocabulary `L`, the problem `problem`, the well-formedness
sentence `wfSentence`, the word of an instance, the reader `parse` and the decoder are
those of the previous statement.
