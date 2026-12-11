# Notes on `Spec.lean`

Statement of Corollary 4.15, item 1, of ten Cate, Kolaitis, Lutz, *Query Repairs*
(ICDT 2025): "⪯^cod-specialization-existence is ExpTime-complete", for the problem
`Problem.IsYes` on `Problem.Instance` defined in `Problem.lean`.

```lean
def MainStatement : Prop := DescriptiveComplexity.EXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
```

`MainStatement` is neither proved nor assumed. Everything else in `Spec.lean` is proved
without `sorry` and without new axioms.

## Overview: instances as word structures

An annotated CQ is serialized as a string (`Spec.serialize`), and the string is encoded
as a finite structure whose elements are its positions (a *word structure*):

| Lean | Role |
|---|---|
| `Spec.L` = `Language.cqWord` | the vocabulary: `lt` (binary), `qry`, `atm`, `pos`, `neg`, `start`, `one` (unary) |
| `Spec.serialize` | the string of an annotated CQ |
| `Spec.encoding` | the `Encoding`: universe `Fin (serialize x).length`, relations from `Spec.wordRel` |
| `Spec.problem` | structures isomorphic to the encoding of a yes-instance |
| `Spec.wfSentence`, `Spec.wellFormed` | the FO sentence describing the strings of the grammar below |
| `Spec.faithful` | `IsYes x ↔ (wellFormed ⊓ problem) (encoding of x)` |
| `Spec.decoding` | computable decoder `Spec.decode`, sound, and total on well-formed structures |
| `Spec.wellFormed_iff` | a finite nonempty structure is well-formed iff it is isomorphic to an encoding |

### The string

The alphabet (`Spec.Sym`) has four delimiters, `q` (query), `a` (atom), `p` (positive
example) and `n` (negative example), and binary digits. Each digit records its value and
whether it is the first digit of its number. The string of `(q, E)` is:

```
q  h₁ … h_k  [a R t₁ … t_m]*            -- the query: answer variables, then body atoms
(p  c₁ … c_k  [a R t₁ … t_m]*)*         -- each positive example: tuple, then facts
(n  c₁ … c_k  [a R t₁ … t_m]*)*         -- each negative example: tuple, then facts
```

Every number (variable, value, relation symbol) is written in binary, most significant
digit first, with no leading zeros (`0` is the single digit `0`). It takes exactly
`Problem.bitLen n = Nat.log 2 n + 1` positions. An atom `R(t₁, …, t_m)` (of the body or
a fact) is the atom delimiter followed by `R`, then `t₁, …, t_m`, so atoms of arity 0 are
allowed. The order of the answer variables, of the arguments and of the tuples is the
order of the positions. The order of the body atoms, of the facts and of the examples
within `E⁺` and within `E⁻` is preserved as well. All positive examples come before all
negative ones.

### The structure

* Universe: the positions `Fin (serialize x).length`.
* `lt i j`: `i < j`. The vocabulary contains a linear order because the instance
  consists of ordered lists (answer variables, arguments, tuples, binary digits). With
  successor-style relations instead, well-formedness would require acyclicity, which is
  not first-order.
* `qry`, `atm`, `pos`, `neg`: the position holds that delimiter.
* `start`: the position holds the first digit of a number. `one`: the position holds the
  digit `1`. A digit is a position with no delimiter mark.

The relations are computed by `Spec.wordRel`, a plain computable `def`.

### Size

`Spec.length_serialize : (serialize x).length = Problem.size x`. The universe has exactly
`Problem.size x` elements: one per delimiter (one per query, per atom or fact, per
example, which are the `1 +` terms of `Problem.size`) and one per binary digit (the
`bitLen` terms). Hence `encoding_size : encoding.size = Problem.size` holds by `rfl`, and
both bounds `card_le` and `le_card` hold with `c = d = 1`.

### Why binary, and no capping

The task asks for a unary encoding of a number (as the size of a marked set) wherever the
size bounds allow it, and otherwise allows capping a number when that does not change the
answer. Here every number is an *identifier*: a relation symbol, a variable or a value.
`Problem.size` counts its bit length, and its magnitude is unbounded in the size of the
instance. So a unary encoding violates `card_le`, since an instance with a single
variable `2^s` has size about `s` but would need `2^s` elements.

Capping (`min n B`) would merge distinct identifiers and change the answer, so it is not
allowed. Representing identifiers only by element identity, one element per distinct
name, breaks `le_card` instead: names with long binary representations take few elements.
Hence every number is written in binary, as above, and no number is capped. Numbers are
kept exactly, not renamed, so the decoder recovers the original instance and not just an
isomorphic copy.

## The problem on structures

```lean
def problem : DecisionProblem L where
  Holds A _ := ∃ x, IsYes x ∧ Nonempty (A ≃[L] encoding.Univ x)
```

A structure is a yes-instance exactly when it is (isomorphic to) the encoding of an
annotated CQ for which a ⪯^cod-specialization exists (`Problem.IsYes`). This is the
iso-closure of the encodings of yes-instances, i.e., the set of encoded yes-instances
itself, with no further junk convention: every structure that is not an encoding is a
no-instance of `problem`. Isomorphism-invariance is immediate.

Consequences:

* `problem` already implies `wellFormed` (encodings are well-formed, and `wellFormed` is
  isomorphism-invariant). So `wellFormed ⊓ problem` and `problem` have the same instances.
  The conjunction is kept because the statement is required in this form.
* `Problem.IsYes` includes the well-formedness conditions of `Problem.Instance.WellFormed`:
  consistent arities of relation symbols, safety of the query, and arity of the example
  tuples. These conditions are *semantic*. Instances that violate them are still
  instances (representable values of `Problem.Instance`, encoded like any other) and are
  no-instances, as in `Problem.NOTES.md`. They are deliberately not part of `wfSentence`.
  They are not first-order on word structures anyway, since comparing the lengths of two
  lists requires counting.

## Well-formedness

`wfSentence` is the conjunction of seven first-order sentences (`succ(x, y)` abbreviates
"`x < y` and nothing lies strictly between"; a digit is a position without a delimiter):

| Conjunct | Content |
|---|---|
| `wfOrder` | `lt` is a strict linear order (irreflexive, transitive, total) |
| `wfQuery` | some position holds `q`, and a position holds `q` iff it is the least one |
| `wfLetters` | at most one delimiter per position; `start` and `one` only on digits |
| `wfAtoms` | an atom delimiter is immediately followed by the first digit of a number |
| `wfDigits` | a digit that is not the first digit of a number immediately follows a digit |
| `wfLeading` | no leading zero: a number whose first digit is `0` has no further digit |
| `wfExamples` | no positive-example delimiter after a negative-example delimiter |

It describes exactly the strings generated by
`q N* (a N N*)* (p N* (a N N*)*)* (n N* (a N N*)*)*`, `N` being a binary number without
leading zeros. This is proved in Lean:

* `wellFormed_encoding`: every encoding satisfies `wfSentence`.
* `wellFormed_iff`: a finite nonempty structure satisfies `wfSentence` iff it is
  isomorphic to the encoding of some `Problem.Instance`.

Since `Problem.Instance` has no further constraint, every string of the grammar is the
serialization of exactly one instance (`exists_serialize`, `parse_serialize`).

## Faithfulness

`faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`. The left-to-right
direction uses `wellFormed_encoding`. The right-to-left direction uses the injectivity of
the encoding up to isomorphism (`eq_of_iso`): isomorphic encodings come from the same
annotated CQ, because the isomorphism must preserve the linear order, so the two strings
are equal, and `parse ∘ serialize = id`.

## Decoding

`decode : FinPresentation L → Option Instance` (computable) works as follows:

1. Rank every element by the number of `lt`-predecessors (`rank`), and read the letter at
   each element from its unary marks (`symAt`).
2. List the letters by rank (`wordOf`) and parse the string (`parse`: a lexer for binary
   numbers, then two right folds that rebuild blocks, atoms, examples and the query).
3. Check (`check`, a decidable test) that the rank map is an isomorphism from the
   presented structure onto the encoding of the parsed instance. If it is, return the
   instance; otherwise return `none`.

Soundness: when `decode` returns `x`, the structure is isomorphic to the encoding of `x`,
so `IsYes x ↔ problem S` by the definition of `problem` and `eq_of_iso`.

Totality: every well-formed nonempty presented structure passes the check
(`check_of_wellFormed`). `none` is therefore returned exactly on structures that are not
encodings.

Encoder and decoder were also run on small instances: the round trip, a presentation with
the positions in reverse order, and junk strings such as an atom without a relation
symbol or a leading zero, which decode to `none`.

## Other choices

* **Bit order.** Most significant digit first (`toBits`). No leading zeros, so that every
  number has a unique representation of length `bitLen`.
* **Computing the digits.** `toBits n` is
  `((List.range (Nat.log 2 n + 1)).reverse).map (Nat.testBit n)`: bit `i` of `n` for
  `i = Nat.log 2 n, …, 0`. It has no recursion, and its only bound,
  `Nat.log 2 n + 1 = bitLen n`, is the number of digits written. Its two defining
  equations (`toBits_lt`: one digit below `2`; `toBits_ge`: the digits of `n / 2`, then
  the parity of `n`) are proved as theorems.
* **Positive before negative.** The serialization lists `E⁺` then `E⁻`, each in list
  order. `wfExamples` forbids interleavings, which would otherwise represent the same
  instance with a different string.
* **Lists, not sets.** Duplicate atoms, facts or examples, being entries of the lists of
  `Problem.Instance`, are encoded as separate blocks, consistently with `Problem.size`,
  which counts them separately.
* **Empty structure.** It is not well-formed (`wfQuery` requires a query delimiter). The
  library's decoding only concerns nonempty structures anyway.
* **Arity.** The problem includes all arities `k`, as `Problem.lean` does (the published
  statement). The head of the query, and the tuples, may be empty (Boolean queries).

## Changes from the previous statement

The previous statement (`previous/`) was rejected by the lint of the decoder for a
single flag (`previous/REPORT.md`): "recursion: Spec.parse — the step of List.foldr: the
accumulator is used twice". The fold in question is the second fold of `parse`, whose
step is `readStep`.

`readStep` used to be defined by pattern matching on both of its arguments, the block
and the reading state (the accumulator):

```lean
def readStep : Block → ReadState → ReadState
  | (.atm, ns), s => { s with atoms := ⟨ns.headD 0, ns.tail⟩ :: s.atoms }
  ...
```

With that form, the accumulator is one of the discriminants of the `match`. The linter
then treats every variable bound by a pattern, including the list `ns` of numbers of the
block, as a part of the accumulator. `ns` is used twice in the `atm` case (`ns.headD 0`
and `ns.tail`), so the accumulator counted as used twice. The step really uses each
field of the state at most once, under constructors.

**The only change**: `readStep` now takes the state as a plain parameter and matches on
the block alone:

```lean
def readStep (b : Block) (s : ReadState) : ReadState :=
  match b with
  | (.atm, ns) => { s with atoms := ⟨ns.headD 0, ns.tail⟩ :: s.atoms }
  | (.pos, ns) => { s with atoms := [], pos := ⟨s.atoms, ns⟩ :: s.pos }
  | (.neg, ns) => { s with atoms := [], neg := ⟨s.atoms, ns⟩ :: s.neg }
  | (.qry, ns) => { s with atoms := [], query := ⟨ns, s.atoms⟩ }
```

It is the same function: the four cases and their results are identical. Every proof
about it goes through unchanged.

The vocabulary `L`, the problem `problem`, the well-formedness sentence `wfSentence`,
the serialization, the encoding and the rest of the decoder (`lexAux`, `segStep`,
`wordOf`, `check`, `decode`) are exactly as in the previous statement. No recursion on a
budget (`Coding.Budget`) and no size certificate (`Spec.Bound`) is needed: the linter
accepts the only recursion of the decoder (`lexAux`, structural) and the two folds of
`parse` on its own, and it flags nothing on the encoder. (Before the previous statement,
an earlier one had been rejected because `toBits` used well-founded recursion. That
round made `toBits` non-recursive, as described in "Computing the digits" above.)
