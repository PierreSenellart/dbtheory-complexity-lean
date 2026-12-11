# Notes on `Spec.lean`

`Spec.lean` states Lemma 17 of the paper ("Deciding boundedness of connected linear monadic
queries in plain datalog is PSpace-hard") as

    def MainStatement : Prop := DescriptiveComplexity.PSPACE.Hard (Spec.wellFormed ⊓ Spec.problem)

for the concrete problem `Problem.IsYes` of `Problem.lean`. `MainStatement` is neither proved
nor assumed. Everything else is proved without `sorry` and without new axioms, and
`scripts/check.sh` prints `CHECK PASSED`.

## Changes from the previous statement

The previous statement was rejected by the lint of the decoder, with one flag:

    recursion: Spec.lex [a value that grows with the recursion is used under Spec.value]

The old `Spec.lex` was a structural recursion on the word. It returned the pending run of
digits along with the tokens, and applied `Spec.value` (a binary numeral read as a number) to
the result of the recursive call. The lint does not accept that.

The only change is a new `Spec.lex`, which has no recursion of its own:

    def tokenAt : List Letter → Option Token
      | [] => none
      | c :: w => if c.isDigit then none else some (c, value (w.takeWhile Letter.isDigit))

    def lex (w : List Letter) : List Token :=
      (List.range w.length).filterMap fun i => tokenAt (w.drop i)

- It yields the same token list as the second component of the old `lex`, on every word. The
  first component, the leading digits, was never used.
- `Spec.parse` now folds `Spec.step` over `lex w` instead of `(lex w).2`.
- The proofs about `lex` were rewritten: `lex_cons`, `lex_digits_append`,
  `takeWhile_digits_append` and `lex_flatMap_chunk`. `Spec.parse_word` is unchanged.
- The vocabulary, `Spec.problem`, `Spec.wfSentence`/`Spec.wellFormed`, the encoder and the rest
  of the decoder are exactly as before. No `Coding.Budget.fix` and no `Spec.Bound` certificate
  is needed.
- The lint now reports no flag on either the decoder or the encoder. It runs on the decoder
  only for a hardness statement.

## The encoding in one sentence

An instance `(π, G)` is written as a **word** over a 7-letter alphabet. The finite structure
is the usual structure of that word: its universe is the set of positions, `le` is the order of
positions, and there is one unary predicate per letter.

## Vocabulary `Spec.L`

| symbol | arity | meaning |
|---|---|---|
| `Rel.le` (`leSym`) | 2 | position `x` comes before `y`, or is `y` |
| `Rel.letter c` (`letSym c`), one for each `c : Letter` | 1 | position `x` carries letter `c` |

The letters (`Spec.Letter`) are:

- four **markers**: `rule`, `body`, `arg` and `goal`;
- three **digits**: `zero`, `bit0` and `bit1`.

## The word of an instance (`Spec.word`)

The program is first flattened into a list of **tokens** (`Spec.tokens`). A token is a marker
paired with a natural number.

- Each rule `C(X₁…Xₖ) ← R₁(U₁) ∧ ⋯ ∧ Rₛ(Uₛ)`, taken in list order, gives:
  - `rule C`, then `arg X₁ … arg Xₖ`;
  - for each body atom in list order, `body Rᵢ`, then one `arg u` for each of its arguments,
    in order.
- After all rules comes a single final token, `goal G`.

A token is written as its marker followed by the **binary numeral** of its number
(`Spec.numeral`):

- `0` is written as the single letter `zero`;
- a positive `n` is written with its binary digits, most significant first, as `bit0`/`bit1`.
  The first digit is always `bit1`, so there are no leading zeros.

Every number `n` therefore takes exactly `Problem.bits n = max 1 (Nat.size n)` digit positions
(`Spec.numeral_length`). As an example, `G(x) ← R(x,y) ∧ G(y)` with `G = 5`, `R = 0`, `x = 1`,
`y = 6` gives

    rule 1 0 1  arg 1  body zero  arg 1  arg 1 1 0  body 1 0 1  arg 1 1 0  …  goal 1 0 1

where `1` and `0` stand for `bit1` and `bit0`.

`Spec.encoding.Univ I = Fin (word I).length`. Its relations are `Spec.wordRel (word I)`: `le`
is the order of `Fin`, and `letter c` holds at position `i` iff the `i`-th letter is `c`. The
encoder is a plain computable `def`. It was run on sample instances (with `#eval`) during
development.

### Choices made

1. **Numbers in binary, not unary.** The only numbers in an instance are *names*: relation
   symbols, variables, and the goal. `Problem.size` counts each name occurrence by its binary
   length.
   - A unary encoding (a marked set of `n` elements per name `n`) breaks the `card_le` bound: a
     single variable named `2^k` has size about `k`, but would need `2^k` elements.
   - Capping is not an option either. Replacing names by `min n B` merges distinct large names,
     which changes the answer. The task allows capping only "when this does not change the
     answer".

   So names are written in binary, one position per bit. No other number occurs: arities,
   argument positions and the order of atoms and rules are all carried by the order of the
   positions.
2. **Exact names, exact lists.** The word records every name exactly, and keeps the order of
   the rules, of the body atoms and of the arguments. Duplicates are kept as well. So the
   encoding is injective: `Spec.parse (Spec.word I) = I` (`Spec.parse_word`). Faithfulness
   therefore needs no invariance argument on the datalog side, such as renaming or permuting
   rules.
3. **A separate letter `zero` for the numeral of `0`.** With this letter, "no leading zero"
   becomes a condition on adjacent letters only: after a marker comes `zero` or `bit1`, and
   after `zero` comes a marker. The whole syntax of words then needs only conditions on
   consecutive positions, plus three global conditions (see `wfSentence` below).
4. **Size bounds.** `(word I).length = #tokens + Problem.size I`, and `#tokens ≤ Problem.size I`
   because every name has at least one digit. Hence
   `Problem.size I ≤ card ≤ 2 · Problem.size I` (`Spec.size_le_length_word`,
   `Spec.length_word_le`), and both bounds of `Encoding` are linear.
   `Spec.encoding_size : encoding.size = Problem.size` holds by `rfl`.
5. **A linear order on the universe.** The structures are words, so they carry the order of
   positions. This is the standard way strings are presented as structures. Without it, binary
   numerals and the order of list elements could not be represented.

## Well-formedness `Spec.wfSentence`

`wfSentence = orderAx ⊓ letterAx ⊓ firstAx ⊓ lastAx ⊓ nextAx ⊓ goalAx`. Its meaning is
`Spec.realize_wfSentence : A ⊨ wfSentence ↔ WordAx A ∧ GrammarAx A`.

- `orderAx`: `le` is a linear order (reflexive, antisymmetric, transitive, total).
- `letterAx`: every element carries exactly one letter.
- `firstAx`: the least element carries `rule` or `goal`.
- `lastAx`: the greatest element carries a digit.
- `nextAx`: whenever `y` is the successor of `x`, the pair (letter of `x`, letter of `y`) is
  allowed by `Spec.next`. The successor relation is defined in the formula from `le`. The
  allowed pairs are:
  - marker → `zero` | `bit1`;
  - `zero` → marker;
  - `bit0`/`bit1` → marker | `bit0` | `bit1`.
- `goalAx`: some element carries `goal`, and every element after it carries a digit. This
  makes `goal` unique and puts it in the last token.

These conditions describe exactly the words `word I`:

- a sequence of tokens (a marker, then a numeral without leading zero);
- the first token is `rule` or `goal`;
- the last token is the only `goal` token.

Any sequence of `rule`/`body`/`arg` tokens that starts with `rule` is the token list of a
unique list of rules.

What is proved in Lean is the direction needed for faithfulness: every encoded instance
satisfies `wfSentence` (`Spec.wellFormed_word`). The converse is a sketch and was not checked
in Lean: every well-formed finite structure is isomorphic to `word I` for the instance `I` it
decodes to.

The datalog conditions of `Problem.WellFormed` (safety, monadic, linear, connected, consistent
arities, goal in IDB) are **not** part of `wfSentence`. As in `Problem.lean` (modeling choice 2
there), they belong to the yes-instances, through `Problem.IsYes`. Most of them compare names,
for example "these two occurrences are the same variable". With names written in binary at
arbitrary distance, such comparisons are not first-order over this vocabulary: FO with order
only defines star-free languages.

## The problem `Spec.problem`

    problem A  :↔  ∃ w : List Letter, Nonempty (A ≃[L] Fin (wordPres w).card) ∧ Problem.IsYes (parse w)

A structure is a yes-instance iff it is (isomorphic to) the structure of a word whose decoded
instance is a yes-instance.

- Isomorphism invariance holds by construction.
- On the structure of a word, `problem` is exactly `IsYes (parse w)` (`Spec.problem_wordPres`).
  This uses rigidity: two words with isomorphic structures are equal (`Spec.eq_of_equiv`),
  because an order isomorphism between `Fin n` and `Fin m` is the identity on values.

### `parse` and junk words

`Spec.parse` is total, so every word decodes to some instance:

- `Spec.lex` splits the word into tokens. It is not recursive: for each position `i` in
  `List.range w.length` it applies `Spec.tokenAt` to the suffix `w.drop i`. That suffix gives a
  token exactly when it starts with a marker: the marker, paired with the `value` of the run of
  digits right after it (`List.takeWhile Letter.isDigit`). Digits before the first marker
  therefore give no token, and a marker with no digits after it reads as `0`.
- The tokens are then read right to left by `Spec.step`:
  - `arg v` pushes an argument;
  - `body q` closes a body atom;
  - `rule p` closes a rule;
  - `goal g` sets the goal and discards everything read to its right.
- Atoms or arguments read before the first `rule` are dropped. With no `goal` token, the goal
  is `0`.

These conventions only affect structures that are words but are not well formed. Those never
satisfy `wellFormed ⊓ problem`, so they do not affect the statement. Structures that are not
words at all (non-linear `le`, or a position with zero or several letters) are no-instances of
`problem`.

## Faithfulness (`Spec.faithful`)

`encoding.Univ I` and `Fin (wordPres (word I)).card` carry the same relations
(`Spec.encIso`). The well-formed half is `Spec.wellFormed_word`. The problem half is
`Spec.problem_wordPres` together with `Spec.parse_word`.

## Decoding (`Spec.decoding`)

`Spec.decode : FinPresentation L → Option Problem.Instance` is a plain computable `def`:

1. It checks, by finite enumeration, that the presented structure is a word (`Spec.WordAxB`:
   linear order, exactly one letter per element). If the check fails, it returns `none`.
2. It reads the word off the structure: element `x` goes to position
   `rank x = #{y | y < x}` (`Spec.rank`), and the letter at position `i` is the letter of the
   element of rank `i` (`Spec.letterAt`, `Spec.readWord`).
3. It returns `some (parse (readWord S))`.

Properties:

- **Soundness:** a presented word is isomorphic to the structure of the word read off it
  (`Spec.readIso`). So `IsYes (parse (readWord S)) ↔ problem (Fin S.card)`.
- **Totality:** `wellFormed` implies `WordAxB`, so `decode` returns `some`.
- The decoder accepts any word structure, well-formed or not, and returns `none` only on
  structures that are not words.

The decoder was also run during development. It recovers the instance both from its encoding
and from a presentation that lists the word's positions in reverse order (with `le` reversed
to match).
