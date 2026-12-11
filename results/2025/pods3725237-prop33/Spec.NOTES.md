# Notes on Spec.lean

`Spec.lean` states Proposition 3.3 of Figueira, Morvan, Romero, *Minimizing
Conjunctive Regular Path Queries* (“Testing whether a (U)CRPQ is non-redundant
is ExpSpace-complete”) for the problems of `Problem.lean`, one for each class of
queries `q : Problem.Param` (CRPQs, UCRPQs):

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.EXPSPACE.Complete (Spec.wellFormed q ⊓ Spec.problem q)
```

`MainStatement` is stated, not proved. Everything else is proved in full, using
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
`encoding_size`, `faithful`, `decoding`, and the exactness of well-formedness
(`wellFormed_iff`).

## Overview: instances as words, words as structures

An instance `Γ : Problem.Instance` (a list of CRPQs whose atoms carry NFAs) is
written as a word `ser Γ` over a finite alphabet `Sym`. This word is then
presented as a **word structure**:

* the universe is the set of positions of the word, `Fin (ser Γ).length`;
* the binary relation `lt` is the strict order of positions;
* for each letter `s : Sym`, the unary relation `sym s` holds at the positions
  that carry `s`.

The vocabulary `Spec.Lang` has one binary symbol (`Rel.lt`) and 34 unary
symbols (`Rel.sym s`, one per letter). `Spec.L q` is this vocabulary for both
values of `q`. The class of queries only changes which instances are
yes-instances (`Problem.IsYes q`), not how an instance is written.

### The alphabet `Sym`

* `start`: the first letter of every word.
* `disj`: opens a disjunct (a CRPQ).
* `num k first b`: a binary digit `b` of a number whose **role** is `k`.
  `first = true` marks the most significant digit, which also marks where the
  number begins. The roles (`Kind`) are:
  * `out`: an output variable;
  * `src`, `tgt`: the source and target variables of an atom;
  * `init`, `fin`: an initial or final state of the atom's NFA;
  * `tsrc`, `tlab`, `tdst`: the components `p`, `a`, `q` of a transition
    `(p, a, q)`.

That makes 2 + 8 × 2 × 2 = 34 letters.

### The word of an instance (`ser`)

The word is built from tokens (`toks`, `toksCRPQ`, `toksAtom`):

```
start  ( disj  out*  ( src tgt init* fin* (tsrc tlab tdst)* )* )*
```

* There is one `disj` block per disjunct, in list order.
* In each block come the output variables in order (repetitions kept), then the
  atoms in order.
* An atom `x —A→ y` is written as its source `x`, its target `y`, the initial
  states of `A`, its final states, and its transitions `(p, a, q)`, each list
  in its own order.

Each number `n` with role `k` is written in binary, most significant digit
first (`msb`, `serNum`), on exactly `Problem.bits n = max 1 (Nat.size n)`
letters:

* `0` is the single letter `num k true false`;
* a number `n > 0` starts with `num k true true` (its leading `1`), followed by
  `num k false b` for each remaining digit `b`. There are no leading zeros.

The digits are computed without recursion: `msb 0 = [false]`, and for `n > 0`,
`msb n` is the list of `Nat.testBit n i` for `i` in `List.range (Nat.size n)`,
reversed. The theorem `msb_eq` gives the usual recursive description
(`msb n = msb (n / 2) ++ [n % 2 == 1]` for `n ≥ 2`).

Nothing is dropped or merged: list orders, repetitions (of outputs, atoms,
states, transitions and disjuncts) and the exact values of all numbers are kept.
So `ser` is injective. `parse` reads a word back, and `parse (ser Γ) = Γ`
(`parse_ser`).

## Choices

1. **Numbers are written in binary, not in unary.** Every number in an instance
   is a *name* (a variable, an automaton state, or a letter of the alphabet).
   `Problem.size` charges `bits n` for each of them. A unary encoding (a marked
   set of size `n`) would give a universe exponential in the size, and the
   no-padding bound `card_le` would fail. Capping is not available either: no
   number here is a quantity whose value matters only up to a polynomial bound.
   Replacing a name by `min n B` can identify two distinct names and change the
   answer. So no number is capped, and all numbers are written in binary on
   `bits n` positions.

2. **One element per letter, rather than one per variable/state/letter.**
   Size counts the bit length of every name. A vocabulary with one element per
   name would compress a `k`-bit name into O(1) elements, and the
   no-compression bound `le_card` would fail. Writing the binary digits keeps
   the universe within a constant factor of the size. It also keeps the exact
   value of every name, so the structure determines the instance exactly. No
   renaming argument is needed to relate the two.

3. **A role tag on every digit, and a marked first digit.** The role and the
   `first` flag on each letter make the syntax of words *local*. A word is the
   word of an instance exactly when:
   * its first letter is `start`;
   * every two consecutive letters are `allowed`;
   * its last letter may end a word (`lastOK`).

   `allowed` is a fixed table:
   * a first digit of role `k` may follow what `canFollow` permits;
   * `disj` may follow the end of a disjunct (`endsItem`);
   * a further digit must continue a number of the same role whose first digit
     is not a leading `0`.

   This is what makes well-formedness first-order with only a few quantifiers.

4. **Size bounds.** The tokens of an atom take exactly `Atom.size − 2` letters.
   An atom and its NFA each count one unit in `Problem.size`, and they have no
   letter of their own: they are delimited by the `src` number. Every other
   unit (the instance, a disjunct, the digits of every number) is matched by a
   letter. Hence (`length_ser_le`, `size_le_length_ser`):

   `|ser Γ| ≤ Problem.size Γ ≤ 3 · |ser Γ|`

   The universe has `|ser Γ|` elements. `card_le` holds with `c = 1, d = 1`
   and `le_card` with `c = 3, d = 1`. The universe is never empty: it always
   contains the `start` position. `encoding_size` holds by `rfl`.

5. **The problem on structures (`problem q`).** A structure `A` is a
   yes-instance when it spells the word of a yes-instance:

   `problem q A ↔ ∃ Γ, Problem.IsYes q Γ ∧ Spells A (ser Γ)`

   `Spells A w` says that `A` is, up to isomorphism, the word structure of `w`:
   there is a bijection `e : A ≃ Fin w.length` such that `lt` is the order of
   positions and `sym s` marks the positions of `s`. Isomorphism invariance
   follows by composing with the isomorphism. A structure spells at most one
   word (`Spells.unique`): the position of an element is the number of elements
   before it. A structure that spells no word of an instance is a no-instance.
   Such structures are not well formed in any case (point 6).

6. **Well-formedness (`wfSentence`).** This is a first-order sentence, the
   conjunction of the following conditions:
   * some position carries `start`;
   * `lt` is irreflexive, transitive and total;
   * every position carries at least one letter, and at most one;
   * a position with no predecessor carries `start`;
   * the letter at a position with no successor satisfies `lastOK`;
   * if `y` is the immediate successor of `x` (`lt x y` with nothing in
     between), then the letters at `x` and `y` are `allowed`.

   The finite disjunctions and conjunctions over letters are `Formula.iSup` and
   `Formula.iInf` over the finite type `Sym`.

   `WordSyntax` is the same condition written with the relations of the
   structure, and `realize_wfSentence` proves the two equivalent.

   **Well-formedness is exact** (`wellFormed_iff`): a finite structure is well
   formed if and only if it spells `ser Γ` for some instance `Γ`.
   * The “if” direction (`wordSyntax_of_spells` with `ser_syntax`) gives in
     particular that every encoding is well formed (`wellFormed_encoding`).
   * The “only if” direction has two steps:
     * `spells_of_wordSyntax` reads off the word along the order;
     * `exists_ser_of_syntax` shows that every word of the local syntax is
       `ser Γ` for some `Γ`. Its digits form canonical binary numbers, and its
       tokens follow the grammar above.

   Well-formedness is the same for both classes of queries. It does not
   require a single disjunct for CRPQs, nor equal output arities for UCRPQs.
   Following `Problem.lean` (point 7 of its notes), those restrictions are
   conditions of `Problem.IsYes`. A well-formed structure that writes a list of
   two CRPQs is therefore a well-formed no-instance of the CRPQ problem.

7. **Faithfulness (`faithful`).** An instance `Γ` is a yes-instance if and only
   if its encoding is well formed and satisfies `problem q`. The encoding
   spells `ser Γ` through the identity, and it spells no other word.
   Injectivity of `ser` then gives the answer of `Γ` itself.

8. **Decoding (`decoding`, `decode`).** The decoder is computable. On a
   presented structure `S` it does the following:
   * compute the rank of each element (the number of elements before it);
   * read the candidate word along the ranks (`candidate`);
   * check by a finite computation that `S` is the word structure of that word,
     with each element at the position given by its rank (`checkWord`,
     `readWord`);
   * parse the word (`parse`: first `tokenize`, then `build`, see below);
   * return the result only if writing it back gives the same word.

   Otherwise it returns `none`. The fields are proved as follows:
   * `sound`: `decode_sound`, from `readWord_sound`, `readWord_complete` and
     `parse_ser`;
   * `total`: from `wellFormed_iff` (`decode_total`).

   Moreover the decoder returns an instance *exactly* on the well-formed
   structures (`decode_isSome_iff`). So `none` is precisely the junk case.

   **Reading a word (`parse`).** It has two passes, each a single fold.
   * `tokenize` reads the letters from left to right (`List.foldl tokStep`).
     Its state is a pair: the tokens read completely, and the token being read
     (an option). `start`, `disj` and a first digit `num k true b` move the
     token being read to the end of the list and begin a new one. A further
     digit `num k false b` replaces the value `v` of the number being read by
     `2 · v + b` (`extendTok`). At the end, the token being read is appended
     (`flush`).
   * `build` reads the tokens from right to left (`List.foldr buildStep`).
     The state (`RState`) has one field per part of the instance that may be
     incomplete: the disjuncts read completely (`done`); the outputs and the
     completed atoms of the current disjunct (`outs`, `atoms`); the target,
     initial states, final states and completed transitions of the current
     atom (`tgt`, `inits`, `fins`, `trans`); and the letter and target state of
     the current transition (`lab`, `dst`). Because the reading goes from right
     to left, the first token of an item is the last one read. That token
     completes the item, puts it in front of the list it belongs to, and resets
     the item's fields:
     * `tsrc p` completes the transition `(p, lab, dst)`;
     * `src x` completes the atom `x —⟨inits, fins, trans⟩→ tgt`;
     * `disj` completes the disjunct `⟨outs, atoms⟩`.

     Each other token puts its number in front of a list field, or sets a
     number field. `start` changes nothing. The result is the field `done`.
   * Each step uses each field of the state at most once. It only prepends to
     a list, appends to one, or replaces a field. No state is ever copied, so
     each step takes time linear in the state, and the state is no larger than
     what has been read.

9. **Computability.** The encoder's `relBool` (`wordRel`) compares indices
   and looks up letters in `ser Γ`. The binary digits of a number are taken
   with `Nat.testBit` over `List.range (Nat.size n)`, so the encoder has no
   recursion of its own beyond structural recursion over the instance. The decoder uses `Finset.filter`/`card`
   over `Fin n`, `List.find?`, a decidable check, and the two folds of
   `parse`. The lint of `scripts/CodingLint.lean` accepts the encoder and the
   decoder as written. No `Coding.Budget` recursion and no `Spec.Bound`
   certificate is used. Both are plain
   `def`s. `scripts/CheckSpec.lean` compiles them, and the `#guard`s at the end
   of `Spec.lean` run them:
   * on a sample UCRPQ, `parse (ser Γ) = Γ`;
   * decoding the word structure of that instance, presented with its positions
     in reverse order, recovers it;
   * the empty UCRPQ round-trips;
   * a structure whose positions all carry `start` decodes to `none`.

10. **Vocabulary details.** `Spec.L q` is an `abbrev` for `Spec.Lang`, so both
    names denote the same vocabulary. `ltR` and `symR s` are names for its
    symbols, and `LT x y` and `IsSym s x` read them off a structure.

## Changes from the previous statement

The lint of the encoder and of the decoder (`scripts/CodingLint.lean`) rejected
the previous statement for its parser only. The decoder's folds `tokenize` and
`build` updated their accumulator under `Spec.modLast`, a function that applies
a change to the last element of a list. The lint counts that as an operation
that does not add to its size. The change is confined to the parser:

* `modLast`, `onLastAtom` and `onLang` are removed.
* `tokenize` keeps the token being read apart from the completed tokens
  (state `List Tok × Option Tok`, with `optList`, `extendTok`, `flush`). A
  further digit now changes only that separate component, not the last element
  of a list.
* `build` reads the tokens from right to left with `List.foldr` over the
  flat state `RState`, as described in point 8. It no longer goes from left
  to right, editing the last disjunct, last atom and last transition in
  place.
* `parse = build ∘ tokenize` returns the same instance as before on every
  word of an instance: `parse (ser Γ) = Γ` (`parse_ser`). The proofs of
  `tokenize_ser` and of the `build_*` lemmas were rewritten for the new
  definitions. The proofs that come after them use only `parse_ser`, and they
  are unchanged.

The following are all unchanged from the previous statement:
* the vocabulary;
* the problem on structures (`problem q`);
* the well-formedness sentence (`wfSentence q`, `wellFormed q`);
* the encoding and its word (`ser`, `encoding`, `encoding_size`);
* the structure of the decoder (`readWord`, the check `ser (parse w) = w`,
  `decode`);
* `faithful`, and the statement `MainStatement`.
