# Notes on `Spec.lean`

`Spec.lean` states Proposition 18, item 3, for safety, from "Queries with External Predicates"
(ICDT 2025): deciding whether an RA expression is safe is undecidable. In the library this is

    def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)

The file does not prove `MainStatement` and does not assume it. Everything else is proved in full:
the size bounds of the encoding, `encoding_size`, `faithful`, the soundness and totality of
`decoding`, the fact that every encoded instance satisfies `wfSentence`, and the fact that the
budgeted readers of the decoder compute as the parser of `problem` (`parseInstanceB_eq`).

## Changes from the previous statement

The previous statement (`previous/`) was rejected by the lint of the decoder
(`scripts/CodingLint.lean`). It flagged the four recursive readers that the decoder used:
`readEntries`, `readPatterns`, `readAcc` and `parseExpr`. The first three pass the rest of the
word returned by another reader (`readBits`, `readEntries`, `readPatterns`) to their recursive
call. `parseExpr` passes the rest of the word returned by its first recursive call to its second
one.

**What did not change.** The vocabulary `L`, the encoding (`toks`, `encRel`, `encoding`), the
problem on structures `problem` (with `Reads` and the parser `parseInstance` it uses), the
well-formedness sentence `wfSentence`, and all their proofs are kept exactly as they were. The
old readers stay in the file because `problem` is defined with `parseInstance`. The lint does not
read `problem`. It reads only what the decoder computes.

**What changed: the decoder only.** `decodeInst` now runs `parseInstanceB` instead of
`parseInstance`. `parseInstanceB` is built from new readers written with `Coding.Budget.fix`
(see "Parsing on a budget" below). The new theorem `parseInstanceB_eq : parseInstanceB w =
parseInstance w` holds for *every* word `w`. So `decodeInst` computes exactly what it computed
before (`decodeInst_eq`), and the soundness proof `decodeInst_sound` is the previous one, rewritten
along `decodeInst_eq`.

## Overview of the encoding

An instance `x : Problem.Instance` is first written as a **word** `toks x` over a finite alphabet
`Tok`. It is then encoded as the **word structure** of that word. The universe is the set of
positions `Fin (toks x).length`, and the vocabulary `Spec.L` has the following relations:

| symbol | arity | meaning on `encoding.Univ x` |
|---|---|---|
| `lt` | 2 | the order of positions, `i < j` |
| `lab t`, one per letter `t : Tok` | 1 | position `i` carries the letter `t` |
| `close` | 2 | `i` carries an expression node and `j` is the last position of the subexpression starting at `i` |

There are 32 letters, so the vocabulary is finite: 32 unary relations and 2 binary ones.

### The word

The word lists three parts in order: the database schema, the access schema, and the expression.

* **Database schema** `[a₀, …, aₙ₋₁]`: for each entry, the letter `dbEntry` followed by the
  arity `aᵢ` in binary.
* **Access schema** `[(k₀, E₀), …]`: for each entry, the letter `accEntry`, the arity `kᵢ` in
  binary, and then each access pattern `I ⇝ O` of `Eᵢ`. A pattern is written as the letter
  `pattern`, then for each position of `I` the letter `inPos` followed by the position in binary,
  then for each position of `O` the letter `outPos` followed by the position in binary.
* **Expression**, in prefix (Polish) notation:
  * `R` (database predicate): `nDb`, then `min R B` letters `unit`;
  * `L` (external predicate): `nExt`, then `min L B` letters `unit`;
  * a constant tuple `α`: `nConst`, then for each value the letter `cval` followed by the value
    in binary;
  * `E₁ ∪ E₂`, `E₁ − E₂`, `E₁ × E₂`: `nUnion` / `nDiff` / `nProd`, then `E₁`, then `E₂`;
  * `σ_{i=j}(E)`: `nSelect`, then `i` in binary, then `j` in binary, then `E`;
  * `π_s(E)`: `nProj`, then for each entry of `s` the letter `pval` followed by the entry in
    binary, then `E`.

  Here `B = Problem.size x` (see "Capping" below).

**Bits.** A number `n` is written as its binary digits, least significant first, one letter
`bit c b` per digit. The number `0` is written with the single digit `0`, so `n` takes exactly
`Problem.numSize n` letters. Each bit letter also carries the kind `c : BitCtx` of number it
belongs to. The kinds are: database arity, access arity, input position, output position,
constant value, projection position, first selection position, and second selection position.
Because of these kinds, the letter sequence of the schema part is a local language, and the two
positions of a selection are delimited without a separator.

**Finite sets.** The positions of `I` and of `O` are written in increasing order. The access
patterns of `E(L)` are written in the order of a fixed injective code `patCode` of patterns. The
encoder is a computation, and Mathlib has no computable way to list a `Finset` without an order,
so these orders are needed. The problem and the decoder do not depend on the order: the reader
rebuilds the sets with `List.toFinset`.

## Numbers: unary or binary, and capping

`Problem.size` counts every number by its binary length. Each encoding must satisfy
`card ≤ c·(size+1)^d` (`card_le`) and `size ≤ c·(card+1)^d` (`le_card`). For each kind of
number, the choice was:

* **Predicate names `R` and `L` in the expression: unary, after capping.** A name is written as
  the size of a marked set of positions: the `unit` letters that follow its node. A name can be
  arbitrarily larger than the instance, for example `Expr.db (2^100)` with an empty schema. So the
  encoder first replaces each name `R` by `min R B` with `B = Problem.size x`, which is
  polynomial (linear) in the size of the instance.
  * This does not change the answer, and this is proved: `isYes_capInstance` gives
    `IsYes (capInstance x) ↔ IsYes x`.
  * Reason: the schemas have at most `B` entries, so a name below `B` is unchanged, and a name
    `≥ B` is out of range both before and after capping. The instance is then ill-formed in both
    cases, which is a no-instance (`Problem.NOTES.md`, item 4).
  * With the cap, each name takes at most `B` letters, which keeps `card_le`. Each name also
    takes at least `min(R, B) ≥ numSize R − 1` letters, which keeps `le_card`.
* **Everything else: binary.** This covers database and external arities, positions in access
  patterns, selection and projection positions, and the values of constant tuples. Unary is
  ruled out by `card_le`: a single arity `2^k` has size `O(k)`. Capping is ruled out because it
  can change the answer:
  * arities and positions are compared with each other, through equal arities for `∪`/`−` and
    positions bounded by arities;
  * arities also fix the length of the tuples of interpretations and databases;
  * values of constants are compared for equality by `σ` and `−`;
  * these numbers can exceed any polynomial bound in a well-formed yes-instance.

  Two distinct large numbers would be merged by a cap, which can turn a no-instance into a
  yes-instance (e.g. `db 0 ∪ db 1` with arities `2^k` and `2^k+1`).

**Size bounds** (proved, `length_toks_le` and `size_le_length_toks`):
`card = (toks x).length ≤ (size x + 1)^2` and `size x ≤ 2·card`. The declared size is
`Problem.size` itself, so `encoding_size` holds by `rfl`.

## The problem on structures: `Spec.problem`

`problem A` holds when **`A` reads as a yes-instance**: `∃ x, Reads A x ∧ Problem.IsYes x`.
`Reads A x` means all of the following:

* every element of `A` carries exactly one letter;
* `lt` is a strict linear order of `A`, given by an order isomorphism `A ≃ Fin n`;
* the word read along `lt` parses to `x` (`parseInstance`).

`Reads` does not look at `close`. Isomorphism invariance is proved (`reads_of_equiv`).

The parser `parseInstance` is a recursive-descent reader with fuel; the fuel it uses is the length
of the word. It is the left inverse of the encoder up to capping: `parseInstance (toks x) =
some (capInstance x)` (`parseInstance_toks`). It is lenient in a few ways:

* sets may be listed in any order or with repetitions;
* a number may have leading zero digits or no digits at all (value `0`);
* names may be any number of `unit` letters.

These words are read as the evident instance.

The concrete yes-predicate `Problem.IsYes` already includes the typing conditions of the
expression (`Problem.WellFormed`: names in the schemas, equal arities, positions in range).
These conditions are part of the *problem*, not of structural well-formedness. An ill-typed
instance is encoded like any other, and it is a no-instance.

**Faithfulness** (`faithful`, proved):

* the encoding of `x` reads as exactly one instance, `capInstance x` (`reads_encoding`): the only
  order isomorphism of `Fin N` onto some `Fin n` is the identity;
* `IsYes (capInstance x) ↔ IsYes x`;
* every encoding satisfies `wfSentence` (`wellFormed_encoding`).

## Well-formedness: `Spec.wfSentence`

`wfSentence = wfWord ⊓ wfGrammar` is a single first-order sentence over `Spec.L`, written with the
library's `fo%` syntax.

* `wfWord`: `lt` is irreflexive, transitive and total, and every element carries exactly one
  letter. So the structure is a word structure.
* `wfGrammar`: the word follows the grammar of encoded instances, and `close` is the
  end-of-subexpression relation. The conjuncts are:
  * `wfStart`: the first position carries `dbEntry`, `accEntry` or an expression node;
  * `wfStep`: the letter after each letter of the schema part is one that `nextOK` allows. This
    is the local automaton of the language `(dbEntry bit*)* (accEntry bit* (pattern (inPos bit*)*
    (outPos bit*)*)*)*` followed by a node, where each bit has the kind of its entry;
  * `wfRoot`: there is a node. For the first node, the root, `close` points to the last position
    of the word;
  * `wfCloseDom`, `wfCloseFun`: `close` relates only nodes to positions at or after them, and
    relates each node to exactly one position;
  * `wfLeaf`: a name node is followed, up to its `close` position, by `unit` letters only;
  * `wfConst`: a constant node is followed, up to its `close` position, by `cval` letters and
    constant-value bits, the first of them not being a bit;
  * `wfBinary`: a node for `∪`, `−` or `×` is immediately followed by a node `c₁`. The position
    right after `close(c₁)` is a node `c₂`, and `close(c₂) = close(node)`;
  * `wfSelect`: a selection node is followed by first-position bits, then second-position bits,
    then a node `c` with `close(c) = close(node)`;
  * `wfProj`: a projection node is followed by `pval` letters and projection bits, the first of
    them not being a bit, then a node `c` with `close(c) = close(node)`.

The prefix notation of the expression is context-free and not regular. Without `close` it could
not be cut out by a first-order sentence over words, and `close` is in the vocabulary for this
reason. With `close`, every condition above is local: it relates a node, the successor of a
position, and the `close` position of a node.

**What is proved, and what is by design only.**

* Proved in Lean: every encoded instance satisfies `wfSentence` (`wellFormed_encoding`).
* By design, not checked in Lean: a structure satisfies `wfSentence` exactly when it is
  isomorphic to a word structure that (i) is accepted by the lenient grammar of `parseInstance`,
  so it reads as an instance, and (ii) has `close` equal to the end-of-subexpression relation.
  Sketch of the argument:
  * `wfStart` and `wfStep` force the positions before the first node to spell the schema part.
  * By induction on the length of the interval from a node to its `close` position,
    `wfLeaf`/`wfConst`/`wfBinary`/`wfSelect`/`wfProj` force that interval to be exactly one
    subexpression, which `parseExpr` reads and leaves the next position untouched.
  * `wfRoot` makes the root's subexpression end the word.

  Neither claim is needed by the library's `Decoding`, which is total and sound on all structures
  (below).

## Decoding: `Spec.decoding`

The decoder `dec S = some (decodeInst S)` is a plain computable definition. Given a finite
presentation `S`, it does the following:

1. It computes the rank of each element: the number of elements before it in `lt`.
2. It checks two things (`orderOK`, `labelsOK`): that `lt` is a strict linear order numbered by
   the ranks, and that every element carries exactly one letter.
3. It reads the word along the ranks (`word`) and runs `parseInstanceB` on it. This computes the
   same as `parseInstance` (`parseInstanceB_eq`).
4. If every step succeeds, it returns the parsed instance. Otherwise it returns the fixed
   no-instance `noInst = ⟨[], [], db 0⟩`, whose expression names a predicate that is not in the
   empty schema.

* **Soundness** (`decodeInst_sound`, proved): `IsYes (decodeInst S) ↔ problem (Fin S.card)`.
  The checks succeed exactly when an order isomorphism exists, and then the order isomorphism is
  the rank function. So the word read by the decoder is the word of `Reads`. A structure that
  does not read as any instance is a no-instance of `problem`, so `noInst` is the right answer
  for it.
* **Totality** holds on *every* structure, not only on well-formed ones.

The decoder decides whether the structure reads as an instance, but it does not decide safety.
On structures that read as an instance, it returns that instance.

### Parsing on a budget

The readers of the decoder are recursions on a budget (`Coding.Budget.fix`). Each step is a named
definition (`readEntriesF`, `readPatternsF`, `readAccF`, `parseExprF`), and the reader is `Budget.fix`
of its step (`readEntriesB`, `readPatternsB`, `readAccB`, `parseExprB`).

* A reader does not return the rest of the word. It returns what it read together with the
  **number of letters it read**. The reading goes on at `l.drop n`, where `n` is that number.
  Examples: `readBits c rest` reads `(readBits c rest).1.length` letters, `readUnits rest` reads
  `(readUnits rest).1` letters, and a recursive call `p ← rec rest` reads `p.2` letters.
* A reader that calls another reader does so inside the same computation, so they **share the
  budget**: `readPatternsF` calls `readEntriesB` twice, `readAccF` calls `readPatternsB`, and
  `parseExprF` calls `readEntriesB` (for constants and projections). `readBits` and `readUnits`
  are the structural recursions of the previous statement, unchanged; the lint accepts them on
  their own.
* The decoder starts three computations, with the following budgets:
  * `entriesB` (database schema): `readEntriesB` with budget `l.length + 1`;
  * `accB` (access schema): `readAccB` with budget `3 * l.length + 1`;
  * `exprB` (expression): `parseExprB` with budget `3 * l.length + 1`.

  Here `l` is the part of the word that the reader is run on. All three budgets are counts for
  the lint: a length, a fixed factor, and a constant. No size certificate (`Spec.Bound`) is
  needed.
* `parseInstanceB` then checks that the expression ends the word: what is left after the
  expression, `l.drop n`, is empty.
* `entriesB` and `accB` fall back to `([], 0)` if the budget runs out, and `exprB` returns
  `none`. Since the budgets are large enough on every word (below), these fallbacks are never
  reached.

**The budgets suffice on every word**, not only on well-formed structures. The proofs are by
induction on the depth of `Budget.fixAux`, against the readers with fuel, which are run with a
fuel at least the length of the word:

* `readEntriesB_spec`: started with a budget `m > l.length`, the reader returns the result of
  `readEntries` and the number of letters it read, and spends at most that number plus one.
* `readPatternsB_spec` and `readAccB_spec`: started with a budget `m > 3 · l.length`, the reader
  returns the result of `readPatterns` / `readAcc` and the number of letters it read `k`, and spends
  at most `3k + 1`.
* `parseExprB_spec`: started with a budget `m > 3 · l.length`, the reader fails exactly when
  `parseExpr` fails. Otherwise it returns the same expression and the number `k` of letters it
  read, and spends at most `3k`.
* The rest returned by each old reader is a suffix of its input (`*_suffix`), so it is
  `l.drop (l.length - r.length)` (`drop_of_suffix`).
* `entriesB_eq`, `accB_eq`, `exprB_eq` and `parseInstanceB_eq` put these together.

The total number of recursive calls of the decoder is therefore at most `7 · n + 3` on a word of
`n` letters. Each call does work polynomial in `n` (reading bits and units, `List.drop`).

### The lint

`scripts/check.sh` runs `scripts/CodingLint.lean` on the decoder only (`scripts/lint-sides` is
`dec`). On the decoder it reports:

* `BUDGET` (accepted) for the four budgeted readers;
* `RECOK` for `readBits` and `readUnits`;
* no flag.

The encoder is not linted for this statement, which is a hardness statement. The lint still
prints flags for it (`exprToks`, `Problem.exprSize`, `patCode`), and `check.sh` ignores them.

## Computability

The encoder's `relBool` (`encRel`) and the decoder (`decodeInst`) are plain `def`s without the
`noncomputable` marker. `scripts/CheckSpec.lean` compiles both.

During development, the decoder was also evaluated on a sample instance. That instance has a
predicate name above the cap, two access patterns, and nodes of every arity. The results:

* `decoding.dec` returns `capInstance x` on the presentation of `encoding x`, and also when the
  positions are permuted;
* it returns `noInst` when `lt` is reversed;
* `parseInstanceB` agrees with `parseInstance` on every prefix and every suffix of that word.

These tests are not part of the files. The sentences, `wellFormed`, `labelOf` and `problem` are
`Prop`-level and use classical logic, as usual.

## Summary of choices

1. A word-structure encoding (order plus letters), with the expression in prefix notation, and a
   `close` relation so that the grammar is first-order.
2. Numbers in binary, least significant digit first, one letter per digit. Each bit letter is
   tagged with the kind of number it belongs to. `0` is written with one digit.
3. Predicate names in unary, as the number of marked `unit` positions, after capping at
   `Problem.size x`. The cap is proved not to change the answer.
4. Finite sets written in a fixed order: increasing positions, and patterns ordered by `patCode`.
   The reader ignores this order.
5. `problem` is "reads as a yes-instance". It ignores `close`, and its yes-condition includes the
   typing conditions of `Problem.WellFormed`.
6. `wfSentence` is "word structure + grammar + correct `close`". Every encoding satisfies it.
7. The decoder is total on all structures, and maps those that do not read as an instance to a
   fixed no-instance.
8. The decoder reads the word with recursions on a budget that return the number of letters
   they read, with budgets `n + 1` and `3n + 1` for a word of `n` letters. They are proved to
   compute as the parser `parseInstance` of `problem` on every word.
