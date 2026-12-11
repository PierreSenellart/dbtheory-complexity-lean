# Notes on `Spec.lean`

`Spec.lean` states Corollary 5 of Marcinkowski & Ostropolski-Nalewaja (bag
containment `γ_s ≤∀ γ_b` of Boolean CQ≠ with at most one inequality each is
undecidable) as

    def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)

over the concrete problem `Problem.Instance` / `Problem.IsYes` of `Problem.lean`.
`MainStatement` is neither proved nor assumed. Everything else is proved, with
no `sorry` and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## The encoding: an instance is written as a word

An instance is encoded by its textbook serialization: a word over a fixed
alphabet of eight letters (`Spec.Tok`), seen as a finite structure in the usual
way for words:

* the universe is the set of positions of the word;
* the binary relation `lt` is the order of the positions;
* for each letter `t` there is a unary relation `letter t`, true at the
  positions that carry `t`.

So the vocabulary `Spec.L` has one binary symbol and eight unary symbols. It is
relational and finite. The encoder (`Spec.encoding`) puts the word
`serialize I` on the universe `Fin (serialize I).length`, with `lt` being `<`
on `Fin` and `letter t` true at `j` exactly when the `j`-th letter is `t`.

### The serialization

Letters: the separators `query`, `ineq`, `atom`, `term`; the term tags `var`
and `const`; the binary digits `zero` and `one`.

    instance    ::= query CQ(γ_s) query CQ(γ_b)
    CQ          ::= (atom ATOM)* (ineq INEQ)*      -- atoms in list order, then inequalities in list order
    ATOM        ::= NAME(rel) (term TERM)*         -- arguments in order
    INEQ        ::= TERM term TERM
    TERM        ::= var NAME(x) | const NAME(c)
    NAME(n)     ::= the binary digits of n, least significant first, as zero/one;
                    0 is written as the single digit zero

For example, the atom `R₅(x₀, c₃)` is written
`atom one zero one term var zero term const one one`.

Every list of the concrete instance is written entry by entry, in order, with
repetitions kept: the atom and inequality lists of both queries and the argument
lists of the atoms. This matters for the concrete problem. `Problem.IsYes`
counts inequalities with their multiplicity (a query whose inequality list is
`[p, p]` is a no-instance), and `Problem.size` counts repeated atoms. The
arity of an atom is its number of `term` letters. The number of inequalities of
a query is its number of `ineq` letters. These counts are therefore written in
unary, as sizes of marked sets of positions.

### Numbers and the size bounds

The only numbers in an instance are the names of relation symbols, variables
and constants. `Problem.size` charges each occurrence of a name its binary
length `Problem.bits n = max 1 (Nat.size n)`. A unary encoding of a name (a
marked set of `n` positions) would break the no-padding bound `card_le`: one
atom `R₀(x_{2^k})` has size `O(k)` but would need `2^k` positions. Capping a
name at a polynomial bound is not allowed either: it would merge distinct names
and so change the answer. Names are therefore written in binary, with exactly
`Problem.bits n` digits. This is the only place where the encoding is not
unary.

With this choice:

* a term takes exactly `Term.size` letters;
* an inequality takes exactly its cost `1 + size t₁ + size t₂` in `CQ.size`,
  plus its `ineq` separator;
* an atom takes `Atom.size` letters plus one `term` separator per argument and
  its `atom` separator;
* each query takes one `query` letter (the `+1` of `CQ.size`).

Hence `Problem.size I ≤ (serialize I).length ≤ 3 · Problem.size I`
(`Spec.length_serialize`). Both bounds of `Encoding` are linear:
`card_le` holds with constant 3 and `le_card` with constant 1.
`Spec.encoding_size : encoding.size = Problem.size` holds by `rfl`.

### Computability

`encoding.relBool` is `Spec.encRel`, a plain `def`: it compares two `Fin`
indices, or reads one letter of the computable list `serialize I`. The decoder
`Spec.decode` is a plain `def` as well (see below). Both are compiled by
`scripts/CheckSpec.lean`. They have also been run on sample instances, for
instance to check that `decode` returns the original instance for its encoding
and for a copy of that encoding with the positions renumbered in reverse.

## Well-formedness: `wfSentence`

`wfSentence` says that the structure is a word:

1. `lt` is irreflexive, transitive and total (`x = y ∨ lt x y ∨ lt y x`), so it is a
   strict linear order;
2. every position carries at least one letter (a finite disjunction over `Tok`);
3. no position carries two different letters (a finite conjunction over the
   pairs of distinct letters).

`Spec.realize_wfSentence` proves that the sentence holds exactly when the
Lean predicate `Spec.IsWord` holds. Every encoded instance is a word
(`Spec.isWord_encPres`).

**A choice: syntactically malformed words are well-formed no-instances.**
`wfSentence` does *not* say that the word is a correct serialization
(that each name is nonempty, that an inequality has exactly two terms, and so
on). Such words are kept by `wellFormed` and rejected by `problem`, and the
decoder maps them to a fixed no-instance (`Spec.noInstance`, whose small query
has two inequalities). This is the junk convention the library itself uses
with `W = ⊤` in its binary subset-sum decoder. The set of correct
serializations is star-free and so first-order definable, but it was not put
into `wfSentence`. The yes-instances of `wellFormed ⊓ problem` are the same
either way. Only the set of well-formed no-instances changes.

The input restrictions of Corollary 5 (at most one inequality per query) and
the common-schema condition (`Problem.Instance.WellFormed`, one arity per
relation symbol) are left out of `wfSentence` on purpose. They are part of
`Problem.IsYes` (see `Problem.NOTES.md`), so an instance that violates them is
an instance, and it is encoded as a well-formed no-instance. In particular,
every encoded instance satisfies `wellFormed`.

## The problem: `problem`

`Spec.Accepts A` holds when there are a numbering `o : A ≃ Fin n` and a word
`w : Fin n → Tok` such that

* `o` is the order of `A`: `lt x y ↔ o x < o y`;
* `w` gives the letters: `x` carries `t` exactly when `w (o x) = t`;
* `w` parses (`Spec.parse`) as an instance `I` with `Problem.IsYes I`.

On a word the numbering and the letters are unique, so `Accepts A` says that
the word `A` reads as a yes-instance. On structures that are not finite words,
`Accepts` is false. Invariance under isomorphism (`Spec.accepts_of_equiv`)
comes from moving the numbering along the isomorphism.

`problem` therefore reads the concrete instance off the structure, and the
semantics of bag containment is exactly `Problem.IsYes`, taken from
`Problem.lean` without restating it. The parser `Spec.parse` splits the word on
the separators (`List.splitOn`), level by level (`query`, then `ineq`, then
`atom`, then `term`), and reads the names. It returns `none` on words that are
not serializations. It accepts non-canonical names such as `zero zero`, which
reads as 0 (the encoder never writes these), and reads them as their value.
`Spec.parse_serialize` proves `parse (serialize I) = some I`.

## Faithfulness: `faithful`

`encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)` is proved in full. The
encoded structure is a word whose numbering is the identity and whose letters
are those of `serialize I` (`Spec.spells_encPres`). The word read from it is
therefore `serialize I`, which parses back to `I`.

## Decoding: `decoding`

`Spec.decode : FinPresentation L → Option Problem.Instance`:

1. checks, by a decidable test on the relation table, that the presented
   structure is a word (`Spec.IsWordPres`, the same five conditions as
   `IsWord`), and returns `none` otherwise;
2. computes the rank of each position (the number of positions before it), finds
   the position of each rank, and takes the letter carried by that position,
   which gives the word in the order `lt`;
3. parses the word, returning the parsed instance, or `Spec.noInstance` if the
   word does not parse.

`sound`: whenever `decode S = some I`, `Problem.IsYes I ↔ problem (Fin S.card)`.
The numbering of a word by `lt` is unique, and it is given by the ranks
(`Spec.rank_eq_of_spells`), so the word the decoder reads is the one `problem`
reads (`Spec.wordOf_eq_of_spells`). `total`: on every structure satisfying
`wellFormed` the test of step 1 succeeds, so `decode` returns `some`.

## Other choices

* The vocabulary includes the linear order `lt`. Words come with an order, and
  the order of atoms, of inequalities, of the arguments of an atom and of the
  digits of a name all matter to the concrete instance.
* Lists are not quotiented. Two instances that differ only in the order of
  atoms are encoded differently. Both are faithfully decided.
* `MainStatement` is the library's `coRE.Hard` (cofinal hardness for co-RE)
  of the restriction `wellFormed ⊓ problem`, in exactly the form the task
  prescribes.
