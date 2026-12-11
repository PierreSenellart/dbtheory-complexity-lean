# Notes on `Spec.lean`

`Spec.lean` states Theorem 3 of Marcinkowski & Ostropolski-Nalewaja over finite
structures. The theorem says that for each rational ε > 0, deciding
`(1 + ε) · βs ≤∀^nt βb` for Boolean CQs `βs`, `βb` is undecidable. The statement is
`MainStatement`: for every `q : Problem.Param`, `wellFormed q ⊓ problem q` is co-RE-hard.
It is stated, not proved.

## Changes from the previous statement

The linter rejected the previous decoder with one flag:
`parameter 1 of Spec.View.toInstance has to be fixed`. The cause was that `View`, the
record of the relations of a structure read at ranks, also stored the number of elements
(`card`). `View.num` and `View.count` iterate over `Finset.range v.card`, so their bound
was a field of a record. The linter does not see a field of a record as a count, so it
asked that the whole record be fixed, and it is not.

The fix is to remove `card` from `View` and pass the number of elements as a separate
argument `c : ℕ` of `View.num`, `View.count`, `View.term`, `View.atom` and
`View.toInstance`. The callers pass:
- `Fintype.card A` in `read`;
- `S.card` in the decoder `decode`.

Both are counts for the linter, and the `View.num` powers `2 ^ b` then have a count `b` as
exponent. The functions compute exactly what they computed before. With this change,
`scripts/CodingLint.lean` reports no flag on the decoder, and none on the encoder.

Kept unchanged:
- the vocabulary;
- the encoding (`relNat`, `relBool`, `encoding`);
- the well-formedness sentence;
- the instance read off a structure, and so the problem;
- the overall shapes of the decoder and of the proofs.

The proofs only follow the new argument. In `read_iso`, isomorphic structures have the
same cardinality. In `read_enc` and `decode_sound`, `Fintype.card (Fin n) = n`. Neither
`Coding.Budget.fix` nor a `Spec.Bound` certificate is needed: every recursion in the
decoder is a library iteration over a range or a finite type, and every bound is a
cardinality.

## Vocabulary (`Spec.Rel`, `Spec.Lang`, `Spec.L`)

The vocabulary is relational and fixed. It does not depend on ε: `L q` is `Lang` for
every `q`, because ε is the fixed part of the problem and is not encoded. It has nine
symbols:

| symbol | arity | meaning on an encoding |
|---|---|---|
| `lt` | 2 | the linear order of the universe |
| `inS` | 1 | the element indexes an atom of `βs` |
| `inB` | 1 | the element indexes an atom of `βb` |
| `relBit` | 2 | `relBit(a, b)`: bit `b` of the relation name of atom `a` is 1 |
| `arg` | 2 | `arg(a, p)`: atom `a` has an argument at position `p` |
| `isVar` | 2 | argument `p` of atom `a` is a variable |
| `isVenus` | 2 | argument `p` of atom `a` is ♀ |
| `isMars` | 2 | argument `p` of atom `a` is ♂ |
| `nameBit` | 3 | `nameBit(a, p, b)`: bit `b` of the name of argument `p` of atom `a` is 1 |

## The encoding (`Spec.relNat`, `Spec.relBool`, `Spec.encoding`)

- **Universe.** The encoding of `i` has universe `Fin (Problem.size i)`, one element per
  unit of the declared size, ordered by `lt` as usual. So `card = size` exactly, and both
  polynomial bounds of `Encoding` hold with constant 1 and degree 1. `encoding_size` holds
  by `rfl`.
- **Each element has two roles.** Element `r` is:
  - the *index* of the `r`-th atom of `βs ++ βb`;
  - *position* `r`, used both as an argument position and as a bit position.

  There are fewer than `size i` atoms, and every arity and every name length (in bits) is
  below `size i` (lemmas `length_atoms_lt`, `args_length_lt`, `rel_lt`, `term_size_lt`).
  So every index and position fits in the universe. Elements that play no role are simply
  unused.
- **Which query an atom belongs to.** The atoms of `βs` have indices `0 … |βs|−1` and are
  marked by `inS`. The atoms of `βb` come next and are marked by `inB`. The list order of
  the atoms is kept, and so is each repetition: a list entry is one index. Duplicate atoms
  count in `Problem.size`, so they have to be visible.
- **Numbers written in unary.** Every number whose value is a quantity is the size of a
  marked set:
  - the number of atoms of `βs` is the size of `inS`;
  - the number of atoms of `βb` is the size of `inB`;
  - the arity of atom `a` is the size of `{p | arg(a, p)}`, a prefix of the order.
- **Numbers written in binary.** Relation names, variable names and the names of named
  constants are identifiers, and `Problem.size` counts each of them by its bit length
  (`bits`). A unary encoding would break the no-padding bound: a single variable named
  `2^k` has size about `k`. Capping a name at a polynomial bound would merge distinct
  names and change the answer, so capping is not allowed either. These names are therefore
  written in binary along the order:
  - `relBit(a, b)` holds iff bit `b` of the relation name of atom `a` is 1;
  - `nameBit(a, p, b)` holds iff bit `b` of the name of argument `p` of atom `a` is 1.
- **Kind of each argument.** The kind is given by `isVar`, `isVenus` and `isMars`. An
  argument where none of the three holds is a named constant. ♀ and ♂ have no name bits.
- **ε is not encoded.** It is the parameter `q`.
- **Arity consistency.** `Problem.WellFormed` requires each relation symbol to have one
  arity. Instances that break this are still instances (no-instances, through
  `Problem.IsYes`), and they are encoded like any other. Arity consistency is therefore
  *not* part of the well-formedness sentence. It is part of the problem, because
  `problem` applies `Problem.IsYes`.

The encoder `relBool` is a plain computable `def` (checked by `scripts/CheckSpec.lean`).
A scratch test (not part of the files) ran it, and then the decoder, on an instance of
size 11: decoding the encoding gave the instance back. The decoder is polynomial but of
high degree, since every reading of a ternary relation at ranks scans all triples of
elements. An `#eval` on an instance of size about 45 did not finish within 8 minutes in
the interpreter.

## The problem (`Spec.view`, `Spec.read`, `Spec.problem`)

`problem q` holds on a structure `A` iff:
1. `A` is finite, and
2. the instance `read A` read off `A` satisfies `Problem.IsYes q`.

The instance is read as follows:
- **Ranks.** The rank of an element is the number of elements below it in `lt`. Every
  relation is read at ranks (`at1`, `at2`, `at3`): it holds at a tuple of ranks iff it
  holds at some tuple of elements with these ranks.
- **Number of elements.** It is passed to the reading functions as a separate argument
  `c` (`Fintype.card A`); a `View` holds only the relations read at ranks.
- **Atoms of each query.** With `k` the number of ranks marked by `inS` and `m` the number
  marked by `inB`:
  - `βs` is the list of atoms `0, …, k−1`;
  - `βb` is the list of atoms `k, …, k+m−1`.
- **Each atom.**
  - Its relation name is `Σ_b [relBit(a, b)] 2^b`.
  - Its arity is the number of positions `p` with `arg(a, p)`.
  - Its arguments are the terms at positions `0, …, arity−1` (`View.term`). A name is
    read in binary from `nameBit`.

`read` is defined on every finite structure, including structures that are not
well-formed, where it gives some instance. Ranks, cardinalities and existential readings
are preserved by isomorphisms (`view_congr`, and `Fintype.card_congr` for the number of
elements), so `problem q` is isomorphism-invariant.
On a well-formed structure, `lt` is a linear order, the ranks are `0, …, card−1`, and
`read` recovers exactly the instance the structure represents.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence: the conjunction of sixteen universal clauses.
- `lt` is a strict linear order: irreflexive, transitive and total.
- `inS` and `inB` are disjoint.
- The `inS` elements are downward closed in `lt`, and so are the `inS ∪ inB` elements. So
  the atoms of `βs` come first, then those of `βb`.
- `relBit(a, ·)` and `arg(a, ·)` only hold when `a` is marked by `inS` or `inB`.
- `arg(a, ·)` is downward closed in `lt`, so the argument positions are a prefix.
- `isVar`, `isVenus` and `isMars` only hold where `arg` holds, and they are pairwise
  exclusive.
- `nameBit(a, p, ·)` only holds where `arg(a, p)` holds and the argument is neither ♀
  nor ♂.

These conditions rule out every tuple of a relation outside the places the encoding uses.
A structure satisfying them is meant to be, up to isomorphism, the encoding of `read A`,
except that its universe may have a different number of unused elements. This converse is
not proved in Lean. What is proved is that every encoding is well-formed, together with
the faithfulness and decoding below. The size of the universe is
not constrained: saying it equals `Problem.size` is not first-order. A well-formed
structure of any size represents the instance read off it.

`wf_of` proves that every encoding satisfies `wfSentence`.

## Faithfulness and decoding

- **`faithful q`**: `Problem.IsYes q i ↔ (wellFormed q ⊓ problem q) (encoding of i)`. It
  follows from `wf_of` and from `read_enc`, the round trip: reading the encoding of `i`
  gives back exactly `i`. The round trip rests on:
  - `view_toInstance`;
  - `view_atom`;
  - `sum_testBit`, which says the binary reading of `n < 2^M` over `M` bits is `n`;
  - the size lemmas above.
- **`decoding q`**: its decoder `decode` is computable. It returns
  `some ((view S.relBool).toInstance S.card)` on every presentation `S`, so totality is
  immediate. Soundness holds because the decoded instance is `read` of the presented
  structure. Since `problem` reads every finite structure, the decoder needs no
  well-formedness test and never returns `none`.

## Other choices

- The relation symbols are wrapped as `ltR`, `inSR`, … (of type `Lang.Relations n`) for
  use in the `fo%` syntax of the sentence.
- `wfSentence` and `wellFormed` are `noncomputable`, like the library's own
  well-formedness sentences. `relOf`, `read` and the `Holds` field of `problem` are
  classical. The encoder (`relBool`) and the decoder (`decode`) are computable.
