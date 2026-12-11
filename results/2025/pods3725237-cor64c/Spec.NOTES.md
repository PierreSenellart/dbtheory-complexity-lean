# Notes on `Spec.lean`

`Spec.lean` states Corollary 6.4, item 3, of Figueira, Morvan, Romero,
*Minimizing Conjunctive Regular Path Queries*: the CRPQ and the UCRPQ
minimization problems, restricted to input queries over simple regular
expressions (SREs), are Π^p_2-hard. The concrete problems are those of
`Problem.lean` (`Problem.IsYes q`, for `q = .crpq` and `q = .ucrpq`).

| Declaration | Content |
|---|---|
| `Spec.L q` | the vocabulary `FirstOrder.Language.crpqMin` (the same for both values of `q`) |
| `Spec.encoding q` | the encoding of `Problem.Instance` (the same for both values of `q`), with `size := Problem.size` |
| `Spec.wfSentence q`, `Spec.wellFormed q` | the well-formedness sentence and the problem it defines |
| `Spec.problem q` | the problem on finite structures |
| `Spec.faithful q` | `IsYes q I ↔ (wellFormed q ⊓ problem q) (encoding of I)`, for every instance `I` |
| `Spec.decoding q` | the computable decoder `Spec.decode` with its soundness and totality |
| `MainStatement` | `∀ q, Hard (PiP 2) (wellFormed q ⊓ problem q)` |

Everything except `MainStatement` is proved, without `sorry` and without
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## The vocabulary

`crpqMin` has one binary order symbol, nine unary *sort* symbols, two unary
flags, and five binary relations:

| Symbol | Meaning |
|---|---|
| `lt x y` | `x` comes strictly before `y` in the linear order of the structure |
| `letter x` | `x` is a letter of the alphabet; the `i`-th letter in the order is the letter `i` |
| `kunit x` | `x` is one unit of the (capped) bound `k` |
| `disj x` | `x` is a disjunct (a CRPQ) of the input query |
| `var x` | `x` is a variable of a disjunct |
| `out x` | `x` is a position of the output tuple of a disjunct |
| `atom x` | `x` is an atom of a disjunct |
| `fac x` | `x` is a factor of the SRE labelling an atom |
| `occ x` | `x` is a letter occurrence in a factor |
| `digit x` | `x` is a binary digit (of a variable name or of a letter index) |
| `plus x` | the factor `x` is `a⁺`; a factor without `plus` is a disjunction `a₁ + ⋯ + aₘ` |
| `one x` | the digit `x` is `1` |
| `own x y` | `x` belongs to `y`: a variable, output position or atom to its disjunct, a factor to its atom, an occurrence to its factor, a digit to its variable or occurrence |
| `ptr x y` | the output position `x` holds the variable `y` |
| `src x y`, `tgt x y` | the atom `x` has source (target) variable `y` |
| `lab x y` | the occurrence `x` is an occurrence of the letter `y` |

The order `lt` gives the lists of the instance their order. The positions of
the output tuple, the atoms of a disjunct, the factors of an SRE (whose order
matters: concatenation is not commutative), and the letters of a disjunction
are each listed in the order of `lt` among the elements of the right sort
owned by the same element. The order of the disjuncts is also taken from `lt`,
although it does not matter semantically.

## The encoding

The universe of the encoding of `I` is `Fin (nodes I).length`. Here
`nodes I : List Node` lists the elements in the following order, and `lt` is
the order of positions in this list:

1. the letters `letter 0, …, letter (n-1)` of the alphabet (`n = alphabetSize`);
2. the units `kunit 0, …, kunit (kcap I - 1)` of the bound;
3. for each disjunct `d` (in the order of `I.query`), a block made of
   * the disjunct element `disj d`;
   * for each variable `x` of the disjunct (`Spec.varsOf`: the `List.dedup` of
     the output variables followed by the sources and targets of the atoms),
     the variable element
     `var d x`, followed by the digit elements `vdigit d x i`, for
     `i < bitLen x`;
   * the output positions `out d p`, one per position of the output tuple
     (repetitions of a variable in the tuple give distinct positions holding
     the same variable);
   * for each atom `j`, the element `atom d j`, followed, for each factor `f`
     of its label, by `fac d j f`. That element is followed, for each letter
     `o` of the factor (the single letter of `a⁺`, or the letters
     `a₁, …, aₘ` of a disjunction, with repetitions), by `occ d j f o` and the
     digit elements `odigit d j f o i`, for `i < bitLen` of the letter index.

The relations are computed by `Spec.encRel`, a plain computable function of
the instance (the `#guard`s at the end of `Spec.lean` run it):
* the sort predicates by the kind of the element;
* `plus` holds on the factors of the form `a⁺`;
* `one` holds on the digit `i` of a number `m` when `Nat.testBit m i`, i.e.
  digit `i` is bit `i`, and the digits come in the order of increasing
  significance;
* `own` links each element to its owner as listed above;
* `ptr`, `src` and `tgt` link output positions and atoms to the element of
  their variable in the same disjunct;
* `lab` links an occurrence of a letter `a` to the element `letter a` *when
  `a < n`*. An occurrence of a letter outside the alphabet has no `lab`.

### Numbers

* The **alphabet size** `n` is written in unary, as the number of letter
  elements, and a **letter** in the alphabet is the `a`-th letter element
  (pointed to by `lab`).
* The **bound `k`** is capped: the encoder writes `kcap I = min k (size I)` in
  unary, as the number of `kunit` elements. The size bounds do not allow `k`
  itself in unary, since `k` is written in binary in `Problem.size`. Capping
  does not change the answer: `size I` bounds the number of atoms of every
  disjunct, and `Spec.isYes_cap` shows that capping `k` at any such bound
  preserves `IsYes q`. (When `k` is at least the number of atoms of every
  disjunct, the input query itself is an admissible target, its SRE
  languages being regular, `Spec.isRegular_sreLang`.) The cap is also large
  enough for the size bounds: `bitLen k ≤ kcap I + 1`.
* **Variable names** are numbers written in binary in `Problem.size`. They can
  be neither written in unary (exponential blow-up) nor capped (two variables
  could merge), so each variable element owns the binary digits of its name.
  Without them the universe could be exponentially smaller than the instance:
  a single variable named `2^1000` has size about 1000. The same holds for
  **letter indices**, which can be arbitrarily large when they fall outside
  the alphabet. Every occurrence therefore owns the binary digits of the index
  of its letter, whether or not that letter is in the alphabet; for a letter
  in the alphabet the index is also given, in unary, by `lab`.
* The digits (and `one`) only record the written form of the instance: the
  problem on structures does not read them. Variables are identified by their
  elements, and letters by `lab`.

### Size bounds

With `size = Problem.size`:
* `card ≤ 5 * (size + 1)` (`Spec.length_nodes_le`). Each element is charged to
  a symbol of the instance: a letter, a unit of `min k size`, a disjunct, a
  variable and the bits of its name (at most one variable per occurrence), an
  output position, an atom, a factor, an occurrence and the bits of its index.
* `size ≤ 5 * (card + 1) ^ 2` (`Spec.size_le_length_nodes`). The binary length
  of every variable occurrence is at most the number of digits of that
  variable, and every other symbol has its own element.

## The problem on finite structures

`Spec.problem q` holds on a structure `A` when `lt` is a strict linear order on
`A`, and the concrete instance *read* from `A` in this order is a yes-instance
of `Problem.IsYes q` (`Spec.Holds`). Formally, `Holds` asks for a bijection
`ord : A ≃ Fin m` with `lt x y ↔ ord x < ord y`; such a bijection is unique
(`Spec.holds_iff_of_isOrd`), and isomorphism invariance follows by composing
with the isomorphism. The reading (`Spec.parse`, on presentations numbered in
the order `lt`) is:
* the alphabet has as many letters as there are `letter` elements;
* the disjuncts are the `disj` elements, in order;
* the output tuple of a disjunct `D` is the list of its `out` elements (those
  owned by `D`), in order. Each position gives the variable named by the
  position of its `ptr`-target in the order. Variables are thus named by
  elements, and two positions hold the same variable exactly when they point
  to the same element;
* the atoms of `D` are its `atom` elements, in order, with their `src` and
  `tgt` variables named the same way;
* the SRE of an atom is the list of its `fac` elements, in order. A factor
  with `plus` is `a⁺`, where `a` is the letter of its first occurrence;
  otherwise it is the disjunction of the letters of its occurrences, in order;
* the letter of an occurrence is the rank, among the letters, of its first
  `lab`-target. An occurrence without `lab` gets the letter `n`, outside the
  alphabet. Such a letter makes the instance ill-formed (`Problem.NOTES.md`,
  item 3), as an out-of-alphabet letter does in the concrete instance;
* the bound is the number of `kunit` elements.

The conventions for missing or multiple targets apply only to structures that
are not well formed. A missing `ptr`, `src` or `tgt` target gives the
variable named by the number of elements, which is not the position of any
element. A `plus` factor without an occurrence gets the letter `n`. When there
are several targets, the first one in the order is used. On
well-formed structures every target exists and is unique.

The encoding is read back exactly up to the choices that the concrete problem
does not see (`Spec.parse_enc`, `Spec.readInstance`). Variables get new
injective names (their positions), out-of-alphabet letters all become `n`,
and `k` becomes `min k (size I)`. `Spec.isYes_readInstance` shows that these
changes preserve `IsYes q` (`Spec.isYes_congr`, `Spec.qrel_renameQuery`,
`Spec.isYes_cap`); together with the well-formedness of encodings, this gives
`Spec.faithful`.

## Well-formedness

`wfSentence q` (the same for both `q`) is the conjunction of four first-order
sentences, with Lean readings `WFOrder`, `WFSorts`, `WFTyping` and
`WFFunctional` (`Spec.wellFormed_iff`):
* `lt` is a strict linear order (irreflexive, transitive, total);
* every element has exactly one of the nine sorts;
* `plus` holds only on factors and `one` only on digits; `own` goes from
  variables, output positions and atoms to disjuncts, from factors to atoms,
  from occurrences to factors, and from digits to variables or occurrences.
  `ptr` goes from an output position to a variable, and `src` and `tgt` from
  an atom to a variable, in both cases of the same disjunct (a common owner);
  `lab` goes from occurrences to letters;
* every variable, output position, atom, factor, occurrence and digit has
  exactly one owner; every output position has exactly one `ptr`-target, and
  every atom exactly one `src`- and one `tgt`-target; every occurrence has at
  most one `lab`-target; every `a⁺` factor has exactly one occurrence.

Every encoded instance is well formed (`Spec.wellFormed_encoding`), including
the encodings of concrete instances that are syntactically ill formed (a
letter outside the alphabet, an empty SRE or disjunction, several disjuncts
for the CRPQ problem, disjuncts of different arities). These are no-instances
of both `Problem.IsYes q` and `wellFormed q ⊓ problem q`. Two conditions of the
concrete problem are deliberately left out of `wfSentence`:
* *all disjuncts have the same arity* is not first-order (it compares the
  cardinalities of sets of output positions), so it remains part of the
  problem, as in `Problem.IsYes`;
* *exactly one disjunct* for the CRPQ problem is part of `Problem.IsYes .crpq`
  (any other list is a no-instance), and the encoding and the vocabulary are
  shared by both problems.

Well-formed structures need not be encodings of instances. They may carry
unused variables, digits that do not spell the name of their variable, or
orders that interleave the blocks differently. All of them are read as
concrete instances by the same reading.

## The decoder

`Spec.decode` (a plain computable function) checks that `lt` is a strict
linear order (`Spec.orderOK`) and returns `none` otherwise. If it is, `decode`
renumbers the elements by their rank in `lt` (`Spec.canon`) and returns the
instance read from the result (`Spec.parse`). It is sound for every
presentation (`Spec.decode_sound`): the renumbering is the unique order
isomorphism, so the decoded instance is equidecided with the structure by the
definition of `Spec.problem`. It is total on well-formed presentations
(`Spec.decode_total`). The `#guard`s check
`decode (encPres exampleInstance) = some (readInstance exampleInstance)`.

## Other choices

* **One vocabulary and one encoding for both problems.** The fixed part `q`
  only selects the concrete predicate `Problem.IsYes q`, and therefore
  `problem q`. `L q`, `encoding q` and `wfSentence q` do not depend on `q`.
* **A linear order in the vocabulary.** Concrete instances consist of lists, and
  factor order matters, so `lt` is part of the encoding. Its being a strict
  linear order is part of well-formedness.
* **Finite structures.** `Holds` requires a bijection with some `Fin m`, so it
  fails on infinite structures; the library only considers finite ones anyway.
