# Notes on Spec.lean

Target: Theorem 3.5 of the paper (Theorem 3.12 of the full version), expression
complexity: model checking of linear Boolean FC-Datalog, where the fixed part
`q : Problem.Param` is the alphabet size `k` and the word `w`, and the input is the program
`P : Problem.Program`. `MainStatement` says that for every `q` the problem
`wellFormed q ⊓ problem q` is in PSPACE, and that for some `q` it is PSPACE-hard.

## Vocabulary (`L q`, i.e. `Language.fcProgram`)

The vocabulary is the same for every `q`. It has 21 relation symbols:

| Symbol | Arity | Meaning |
|---|---|---|
| `lt` | 2 | strict linear order of the elements |
| `var`, `sym`, `bitPos`, `decl`, `unit`, `rule`, `eqAtom`, `relAtom`, `pos` | 1 | the nine sorts of elements |
| `univ` | 1 | the variable is the universe variable `u` |
| `ans` | 1 | the relation symbol is `Ans` |
| `bit x b` | 2 | bit number `b` of the name of `x` is 1 |
| `declSym d s` | 2 | the declaration `d` declares the symbol `s` |
| `unitOf e x` | 2 | the unit `e` counts towards the arity of the declaration `x`, or towards the letter of the terminal position `x` |
| `headSym r s` | 2 | the head of rule `r` has symbol `s` |
| `inBody a r` | 2 | the atom `a` is in the body of rule `r` |
| `eqLhs a v` | 2 | the pattern equation `a` is `v ≐ …` |
| `atomSym a s` | 2 | the relation atom `a` has symbol `s` |
| `posOf p o` | 2 | `p` is a position of the head of rule `o`, or of the atom `o` |
| `posVar p v` | 2 | the position `p` holds the variable `v` |

## The encoding (`encoding q`, `encRel`, `validList`)

The universe of the encoding of `P` is `Fin (numElems q P)`. The elements are described by
`Desc` and listed by `validList q P`, kind by kind:

1. one `var` element per distinct variable of `P` (the variables occurring anywhere,
   the universe variable included, deduplicated: `varList`);
2. one `sym` element per distinct relation symbol of `P` (`Ans`, the declared symbols,
   the head symbols and the symbols of relation atoms, deduplicated: `symList`);
3. `M = maxBits P` bit positions, where `M` is the largest binary length (`numSize`) of a
   name of `P`;
4. one `decl` element per entry of `P.relations`, in order, a repeated entry giving
   several elements;
5. for the `i`-th declaration `(R, a)`, `min a (size P + k)` `unit` elements (the arity in
   unary);
6. one `rule` element per entry of `P.rules`, in order;
7. one atom element per atom of each body, by position (an atom written twice is two
   elements); its sort is `eqAtom` or `relAtom`;
8. one `pos` element per argument of each rule head;
9. one `pos` element per symbol of each atom: the pattern `α` of a pattern equation
   `x ≐ α`, the argument list of a relation atom;
10. for each terminal `a` of a pattern, `min a (size P + k)` `unit` elements (the letter
    in unary). A variable symbol has no unit, and neither does the letter 0.

The order `lt` is the order of indices, so it lists the elements kind by kind and, within
a kind, in the order of the lists of `P`. The links are the obvious ones: `declSym`,
`headSym`, `atomSym` point to the `sym` element of the symbol, `eqLhs` and `posVar` to the
`var` element of the variable, `inBody` from an atom to its rule, `posOf` from a position
to its rule or atom, `unitOf` from a unit to its declaration or position. `univ` and `ans`
mark the element of `u` and of `Ans`. `bit x b` holds when bit number `b` of the name of
the variable or symbol `x` is 1 (`Nat.testBit`).

The encoder (`encRel`, through `relIdx`, `descRel1`, `descRel2`) is a computable `def`.

### Choices about numbers

* **Arities and letters are written in unary**, as the number of `unit` elements linked
  to the declaration or to the position. Written uncapped, an arity or a letter in binary
  in `P` could be exponentially larger than `size P`, so the encoder first caps every such
  number at `bound q P = size P + k`. This keeps the answer: an arity is only compared with
  lengths of argument lists, which are below `size P`, and with 0 (for `Ans`), and a letter
  is only compared with `k` (it must be `< k`) and with the letters of `w`, which are `< k`.
  A letter `≥ k` stays `≥ k`, so the program stays outside Σ. The cap is the same for
  arities and letters. With it, a huge arity or letter gives `size P + k` units, which is
  also what the no-compression bound needs.
* **Names (variables and relation symbols) are written in binary**, over the `M` bit
  positions. A name is an identifier: capping it would identify distinct names, and
  writing it uncapped in unary would break the no-padding bound. Names cannot be dropped
  either: with only one element per distinct name, a program whose only variable is
  `2^1000` would have a large size and a constant-size encoding, which breaks the
  no-compression bound. The answer only depends on which occurrences share a name, which is
  given by the links to the same element; the binary names are part of the encoding, and
  the well-formedness sentence requires distinct names to differ on some bit.
* `M` is the largest `numSize` of a name (`numSize n = max 1 (Nat.size n)`), so every
  name fits in `M` bits.

### Size bounds

`(encoding q).size = Problem.size` holds by definition (`encoding_size`). The bounds are:

* `numElems q P ≤ (2k + 7) · (size P + 1)²` (`numElems_le_size`): the numbers of names,
  of bit positions, of declarations, and of rules, atoms and positions together, are each
  at most `size P`, and each arity or letter gives at most `size P + k` units;
* `size P ≤ 4 · (numElems q P + 1)²` (`size_le_numElems`): every name costs at most `M`
  bits, every arity or letter `a` costs `numSize a ≤ 1 + min a (size P + k)`, and every
  delimiter is charged to an element.

### Size certificate

`Spec.Bound.maxBits_le_size` states `maxBits P ≤ Problem.size P`: the number of bit
positions is at most the size of the program, since every name is a summand of the size.
It lets the linter treat `maxBits P`, which is computed by a fold, as a count where the
encoder lists the bit positions (`List.range (maxBits P)` in `validList`).

## The problem on structures (`problem q`, `read`)

A structure is read as a program by `read`, defined on presented structures
(`FinPresentation`):

1. If `lt` is not a strict linear order (`isOrd`), the program is `defaultProgram`, which
   has no declaration and no rule, so it is a no-instance (`Ans` is not declared).
2. Otherwise the elements are renumbered by their rank in `lt` (`rankP`, `unrankP`,
   `canonT`), and `readN` reads the program off the renumbered relations:
   * the universe variable is the first element marked `univ`, `Ans` the first marked
     `ans` (rank 0 if there is none);
   * the declarations are the `decl` elements, in order; the symbol of a declaration is
     the first element it is `declSym`-linked to, its arity its number of units;
   * the rules are the `rule` elements, in order; the head symbol is the first
     `headSym`-linked element, the head arguments are the positions of the rule, in order,
     each read as the first variable it holds; the body is the list of the elements that
     are `inBody`-linked to the rule, in order;
   * an atom marked `eqAtom` is a pattern equation whose left-hand side is the first
     `eqLhs`-linked element and whose pattern is the list of its positions, in order; a
     position holding a variable is that variable, a position holding none is the
     terminal whose letter is its number of units; any other atom is a relation atom read
     from `atomSym` and its positions;
   * names (variables and relation symbols) are ranks of elements.

`canonT S R xs` is `S`'s relation `R` on the elements whose ranks are `xs`, and is false
when some number of `xs` is not the rank of an element. Every relation symbol of the
vocabulary has arity at most 2 (`arity_le_two`), so this check is written as a check of the
(at most two) arguments of the tuple, through `Fin 2`, and not as a check over `Fin k` for
the arity `k` of `R`. `canonT_def` states that it is the same as checking every argument.

`problem q A` holds when `A` is isomorphic to a presented structure `S` with
`Problem.IsYes q (read S)`. The program read off a structure only depends on the
structure up to isomorphism (`read_iso`: ranks are kept by isomorphisms), so this is the
same as asking it for any presentation of `A` (`problem_fin`). Every choice made by
`readN` ("the first", "in order") is through ranks, so it is the same for isomorphic
structures; on well-formed structures each "first" is the unique linked element.

The answer on a structure does not depend on the binary names: two occurrences have the
same name exactly when they are linked to the same element.

## Well-formedness (`wfSentence q`)

A first-order sentence, the same for every `q`, conjunction of:

* `wfOrder`: `lt` is irreflexive, transitive and total;
* `wfSorts`: every element has exactly one of the nine sorts;
* `wfMarks`: exactly one element is marked `univ`, and it is a variable; exactly one is
  marked `ans`, and it is a relation symbol;
* `wfTyping`: each binary relation links elements of the right sorts (`bit`: a variable or
  symbol and a bit position; `declSym`: a declaration and a symbol; `unitOf`: a unit and a
  declaration or position; `headSym`: a rule and a symbol; `inBody`: an atom and a rule;
  `eqLhs`: a pattern equation and a variable; `atomSym`: a relation atom and a symbol;
  `posOf`: a position and a rule or an atom; `posVar`: a position and a variable);
* `wfFunctional`: every declaration has exactly one symbol, every unit exactly one owner,
  every rule exactly one head symbol, every atom exactly one rule, every pattern equation
  exactly one left-hand side, every relation atom exactly one symbol, every position
  exactly one owner;
* `wfPositions`: positions of heads and of relation atoms hold a variable, a position
  holds at most one variable, a unit counts towards a position only if the position
  belongs to a pattern equation and holds no variable;
* `wfNames`: two distinct variables, or two distinct relation symbols, differ on some bit.

Every encoding is well formed (`wf_enc`). The sentence does not require more than what
makes the structure a program: it does not require every variable or symbol to be used,
every bit position to be used by a name, the order to list the elements kind by kind, or
the number of units to be below any cap; such structures are read as described above.

## Faithfulness and decoding

* `faithful q`: `Problem.IsYes q P` holds exactly when the encoding of `P` is well formed
  and in `problem q`. The program read off the encoding of `P` is `P` with its variables
  and symbols renamed injectively and its arities and letters capped (`read_pres`), and
  `IsYes` is invariant under such renamings and caps (`isYes_map`, under the hypotheses
  `RenOK`, which the encoding satisfies: `renOK`).
* `decoding q`: `dec S = some (read S)` for every presented structure `S`. It is a
  computable `def`; it is sound because `problem q (Fin S.card)` is
  `IsYes q (read S)`, and total because it never returns `none`.

## Other choices

* The vocabulary does not depend on `q`; the fixed word `w` and the alphabet size `k`
  only enter through `Problem.IsYes q` in `problem q`, and through the cap
  `size P + k` in the encoder.
* Relation atom arguments and head arguments are positions holding variables, like the
  variable symbols of patterns, so that all argument lists and patterns are positions.
* Repeated entries of `P.relations`, of `P.rules` and of a body are kept, as separate
  elements: `Nodup` of the declared symbols and the per-position count of linearity
  depend on them.

## Changes from the previous statement

The vocabulary, the problem on structures, the well-formedness sentence, the encoding and
the decoding are those of the previous statement: the structures, the relations of the
encoding and the program read off a structure are unchanged. Two changes answer the flags
of the linter:

* **Decoder** (`canonT`, flag "parameter 3 of `Spec.canonT` has to be a count"): the check
  that every argument of a tuple is the rank of an element was a decidable `∀ i : Fin k`
  over the arity `k` of the relation symbol. It is now a check over `i : Fin 2` with
  `i < k`, which is equivalent because every arity is at most 2 (`arity_le_two`). The
  function is the same (`canonT_def`); the proofs that unfolded `canonT` now rewrite with
  `canonT_def`.
* **Encoder** (flags "parameter 2 of `Spec.encRel` / `Spec.numElems` has to be fixed"):
  these came from `List.range (maxBits P)` in `validList`, where `maxBits P` is a fold
  that the linter does not recognize as a count. The size certificate
  `Spec.Bound.maxBits_le_size` (`maxBits P ≤ Problem.size P`) was added; the definition of
  the encoder is unchanged.
