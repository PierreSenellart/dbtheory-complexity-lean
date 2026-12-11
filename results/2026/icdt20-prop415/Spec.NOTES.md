# Notes on `Spec.lean`

Paper: Bienvenu, Figueira, Lafourcade, *Responsibility Measures for Conjunctive
Queries with Negation* (ICDT 2026). Result: Proposition 4.15, `SVC^pdr_{q_{R¬ST}}`
is #P-hard, for the fixed query `q_{R¬ST} = ∃x, y. R(x) ∧ ¬S(x, y) ∧ T(y)`.

The concrete problem is the one in `Problem.lean`. An instance is a pair `(D, α)`. Its
number is `Problem.count (D, α) = |D|! · Sh(D, ξ^pdr_q, α)`, and its rational value is
`Sh = count / |D|!` (see `Problem.NOTES.md`). Both directions of this transformation
take polynomial time. The statement is

```lean
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)
```

## Vocabulary `Spec.L`

It is declared with the library's `fo_language` command. It has six relation
symbols:

| symbol | arity | meaning on an encoded instance |
|---|---|---|
| `svR` (`r`) | 1 | `R(c) ∈ D` |
| `svS` (`s`) | 2 | `S(c, d) ∈ D` |
| `svT` (`t`) | 1 | `T(c) ∈ D` |
| `svMarkR` (`markR`) | 1 | `α = R(c)` |
| `svMarkS` (`markS`) | 2 | `α = S(c, d)` |
| `svMarkT` (`markT`) | 1 | `α = T(c)` |

Here `c` and `d` are the constants that the elements stand for. The first three
symbols carry the database. The other three carry the distinguished fact `α`, using
the marking symbol that has `α`'s relation and arity.

## The encoding (`Spec.encoding`)

* **Universe**: `Fin (Problem.size I)`.
* **Constants.** Let `instConsts I = adom D ∪ consts(α)`, and let `constList I` be
  this set sorted in increasing order. For `j < k = |instConsts I|`, element `j`
  stands for the constant `constAt I j`, the `j`-th entry of `constList I`.
  Elements `j ≥ k` are padding and are in no relation.
  `length_constList_le` proves `k ≤ Problem.size I`: each constant occurs in some fact,
  and every fact has size at least its number of constants.
* **Relations.** `relBool` decides membership of the fact made of the constants
  `constAt I (x i)` in `D` (for `r`, `s`, `t`), or its equality with `α` (for the
  marking symbols). It also checks that every argument is below `k`.
* **Size.** `encoding.size = Problem.size` holds by `rfl` (`encoding_size`). The
  universe has exactly `Problem.size I` elements, so both bounds are linear
  (`c = 1`, `d = 1`).

### Why the universe is padded

`Problem.size` counts the binary length of every constant. A universe holding one
element per constant would break the `le_card` bound: the instance `({R(2^m)}, R(2^m))`
has size about `2m`, but only one constant. The other way to satisfy the bound
would be to write each constant's binary digits into the structure. The count does not
need them, because `count` depends on the constants only up to an injective renaming
(lemma `count_map`). So the encoding keeps only the order of the constants (their
index in `constList`) and pads the universe to the declared size. The padding is
linear, so `card_le` holds.

### Numbers, unary encoding, capping

The input contains no number other than the constants. Constants are identities, and
the count is invariant under renaming them injectively. So no number needs a unary
encoding, and the encoder caps nothing. The count is the output of the problem and is
not encoded.

### `α ∉ D`

`Problem.Instance` allows `α ∉ D`, with count `0`. The encoding handles this case the
same way: the marked tuple does not have to be in `r`, `s` or `t`. The abstract count
is then `0` as well.

## The counting problem (`Spec.problem`)

For a structure `A`, `Spec.countOf A` is defined as follows:

* If `A` is infinite, it is `0`.
* If `A` is finite, number its elements by an arbitrary bijection `Fintype.equivFin`
  with `Fin n`, and read the database `dbOf ι` and the marked facts `markedOf ι`
  through this numbering `ι`. Both are built by `factsOf` from the truth tables of the
  symbols. The count is `valueOf (dbOf ι) (markedOf ι)`:
  * if exactly one fact `α` is marked, it is `Problem.count (dbOf ι, α)`;
  * otherwise, it is `0`.

`valueOf_indep` and `countOf_eq` prove that the result is the same for every
injective numbering. This gives isomorphism invariance (`countOf_iso`). The definition
is noncomputable, because it reads the relations of an arbitrary structure.

Elements in no relation have no effect, so padding is invisible. Any tables for `r`,
`s` and `t` define a database, so no other junk exists.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence, written with the library's `fo%` syntax. It
states that exactly one tuple lies in `markR`, `markS` and `markT` together, as a
disjunction of three cases:

* one `markR` element, and nothing in `markS` or `markT`;
* one `markS` pair, and nothing in `markR` or `markT`;
* one `markT` element, and nothing in `markR` or `markS`.

`realize_wfSentence` and `factsOf_eq_singleton_iff` prove that, under an injective
numbering, it holds exactly when the set of marked facts is a singleton. So on finite
structures, `problem.restrict wfSentence` and `problem` agree: `problem` is already
`0` where `wfSentence` fails. Every encoded instance satisfies `wfSentence`.

## Faithfulness (`Spec.faithful`)

Number the encoded universe by `Fin.val`, then rename by `constAt I`. This gives back
exactly `D` (`enc_dbOf`) and `{α}` (`enc_markedOf`). The renaming `constAt I` is
injective on the indices below `k` (`constAt_injOn`), and these are the only elements
occurring in facts (`enc_injOn`). `count_map` then gives the equality of counts, and
the singleton gives well-formedness. Proving `count_map` required re-indexing the sum
over orderings in `Problem.shapleyNumerator` along the renaming. It also uses the
characterization of `ξ^pdr` on subsets of `D` (`hasSupport_iff`): `B ⊆ D` contains a
positive support iff `R(x), T(y) ∈ B` for some `x, y` with `S(x, y) ∉ D`.

## The decoder (`Spec.decoding`)

`decode` is computable. It names element `j` of the presented structure by the
constant `j`. It builds the database `decDb` and the marked facts `decMarked` from
the presented tables (`relBool`).

* If `decMarked` has exactly one element, the decoder returns `(decDb, that fact)`.
  The fact is extracted with the computable `Finset.choose`.
* Otherwise, it returns `none`.

Soundness: the count of the decoded instance equals `problem` on the presented
structure, because numbering by `Fin.val` is one of the injective numberings that
`countOf_eq` allows. Totality: a well-formed presentation has exactly one marked fact,
so it always decodes.

## Executability check

Take `I0 = ({R(5), S(5,7), T(7), T(9)}, R(5))`.

* `Problem.size I0 = 24`, `constList I0 = [5, 7, 9]`, and `Problem.count I0 = 12`.
  This is right: `α = R(5)` is pivotal exactly when `T(9)` precedes it, and that
  happens in 12 of the 24 orderings.
* Decoding the encoded structure gives an instance with 4 facts, `α = R(0)`, and count
  12.
* With `α = T(1000) ∉ D`, the count is `0`, and decoding gives `α = T(3)` with count
  `0`.

These were checked with `#eval` outside the project. The test file is not part of the
deliverable.
