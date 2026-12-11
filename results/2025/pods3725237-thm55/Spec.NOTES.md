# Notes on `Spec.lean`

`Spec.lean` writes the instances of `Problem` (an alphabet `A`, a UCRPQ `Γ` labelled by
SREs, a bound `k`) as finite structures over the relational vocabulary `Spec.L`
(`Language.ucrpqInst`). It defines the problem on structures (`Spec.problem`), the
well-formedness sentence (`Spec.wfSentence`, `Spec.wellFormed`), the encoding
(`Spec.encoding`, with `Spec.encoding_size`), its faithfulness (`Spec.faithful`), the decoding
(`Spec.decoding`), and `MainStatement`. Everything except `MainStatement` is proved, with no
`sorry` and only the standard axioms; `scripts/check.sh` prints `CHECK PASSED`.

## The vocabulary

| symbol | arity | meaning |
|---|---|---|
| `pos` | 1 | a position of the *ruler* |
| `posLt` | 2 | the strict order of the ruler |
| `arityMark` | 1 | marked elements whose number is the arity |
| `kMark` | 1 | marked elements whose number is the bound `k` |
| `letter` | 1 | a letter of the alphabet |
| `bit x p` | 2 | the number written on `x` (an alphabet letter or a letter occurrence) has bit 1 at the rank of `p` |
| `disj` | 1 | a disjunct (CRPQ) of the union |
| `outHas d p` | 2 | the output tuple of `d` has an entry at the rank of `p` |
| `outBit d p q` | 3 | that entry (a variable) has bit 1 at the rank of `q` |
| `atomOf a d` | 2 | `a` is an atom of `d` |
| `srcBit a q`, `tgtBit a q` | 2 | the source / target variable of `a` has bit 1 at the rank of `q` |
| `plusAt a p` | 2 | the factor at the rank of `p` in the SRE of `a` is `b⁺` |
| `plusBit a p q` | 3 | the letter `b` of that factor has bit 1 at the rank of `q` |
| `altAt a p` | 2 | the factor at the rank of `p` in the SRE of `a` is a sum `b₁ + ⋯ + bₘ` |
| `altOcc o a p` | 3 | `o` is a letter occurrence of the sum factor at the rank of `p` in the SRE of `a` (its letter is written on `o` by `bit`) |

The *rank* of an element is the number of positions strictly before it (`Spec.rRank`).

## The encoding (`Spec.encoding`, `Spec.encRel`)

The universe of the structure written for an instance `i` is the sum type `Spec.U i`:

1. the ruler, `Fin (rulerLen i)`, ordered by `posLt` as the natural numbers are;
2. one element per letter of `A` (the subtype `{a // a ∈ A}`);
3. one element per disjunct of `Γ` (indexed by its place in the list);
4. one element per atom of each disjunct (`Spec.AIdx`, indexed by disjunct and place);
5. one element per letter occurrence in a sum factor (`Spec.OIdx`, indexed by atom, factor
   and place in the sum).

The relations are computed by the Boolean function `Spec.encRel` (a plain `def`):

* **Ordered lists** – an output tuple and the factors of an SRE are the lists whose order
  matters. Entry `j` of a list is attached to the position of rank `j` of the ruler
  (`outHas`, `outBit` for output tuples; `plusAt`, `plusBit`, `altAt`, `altOcc` for the
  factors). An entry is the pair (owner, position), not an element, so an owner has at most
  one entry per position by construction.
* **Lists whose order does not matter** – the disjuncts of the union, the atoms of a disjunct
  and the letters of a sum factor. These are elements, linked to their owner (`atomOf`,
  `altOcc`). Their order is not recorded; duplicates are kept as distinct elements. In
  `Problem`, satisfaction and well-formedness only use membership in these lists
  (`∃ γ ∈ Γ.disjuncts`, `∀ t ∈ γ.atoms`, `∃ a ∈ as`), so the order is irrelevant to the
  answer (`Spec.SimI.isYes_iff`).
* **Names** – letters and variables are natural numbers in `Problem`, and `Problem.size`
  counts them in binary. Every such number is written in binary on the ruler: bit `j` of the
  number is set at the position of rank `j` (`bit` for alphabet letters and for letter
  occurrences of sums, `plusBit` for the letter of a factor `b⁺`, `outBit` for output
  variables, `srcBit` / `tgtBit` for atom endpoints). There are no variable elements: as in
  `Problem`, a variable *is* its name, scoped to its disjunct, and two entries with the same
  name denote the same variable. Letters occurring in SREs are written by their names too,
  not as links to the alphabet elements; whether they belong to `A` is read off the names.
* **Arity and bound, in unary after capping** – the arity and `k` are written in unary as the
  number of marked elements: `arityMark` marks the positions of rank `< arityCap i` and
  `kMark` the positions of rank `< kCap i`. Binary numbers here would make the universe
  exponential in the size, so they are capped first:
  * `arityCap i = min arity (outTotal i + 1)`, where `outTotal i` is the total length of the
    output tuples. If the arity exceeds `outTotal i + 1`, every output tuple is shorter than
    both the arity and the cap, so the instance is a no-instance before and after capping
    when there is a disjunct; with no disjunct it is a yes-instance before and after.
  * `kCap i = min k (atomTotal i)`, where `atomTotal i` is the total number of atoms. If
    `k ≥ atomTotal i`, the query `Γ` itself, with each SRE turned into a regular expression
    (`Spec.sreRE`, `Spec.toRE`), has at most `k` atoms per disjunct, so the instance is a
    yes-instance exactly when it is well formed, before and after capping.

  `Spec.isYes_capped` proves `IsYes (capped i) ↔ IsYes i`. Both caps are at most the size of
  the instance.
* **Ruler length** – `rulerLen i` is the maximum of the capped arity, the capped bound, the
  length of every output tuple and every SRE, and the binary length `bits n` of every number
  of the instance (letters of `A`, letters in SREs, variables, and also the arity and `k`).
  So positions index every ordered list and every binary digit. The binary lengths of the
  arity and of `k` are included although these two numbers are written in unary: `Problem.size`
  counts them in binary, and without them the size of an instance with a huge arity or bound
  would not be polynomial in the universe (the `le_card` bound of `Encoding`).

Nothing marks junk. A non-well-formed instance (an output tuple of the wrong length, an SRE
with no factor, an empty sum, a letter outside `A`) is written as it is, and the instance read
back has the same defect.

### Size bounds

`encoding.size` is `Problem.size` (`Spec.encoding_size` is `rfl`). The universe has
`rulerLen i + |A| + #disjuncts + #atoms + #sum-letter occurrences` elements (`Spec.card_U`).
Each term is at most `Problem.size i`, so `card ≤ 5 · size` (`card_le` with `c = 5, d = 1`).
Every number counted by `Problem.size` has at most `rulerLen i` bits, and the numbers of
letters, disjuncts, atoms and occurrences are at most the cardinality, which gives
`size ≤ 11 · (card + 1)³` (`le_card` with `c = 11, d = 3`).

The ruler length `rulerLen i` is a maximum of capped numbers, bit lengths and list lengths, and
the linter does not recognize it as a count. The size certificate `Spec.Bound.rulerLen_le`
(`∀ i, rulerLen i ≤ Problem.size i`, with no hypothesis) bounds it by the size of the
instance, which the linter does recognize as a count. The type `Fin (rulerLen i)` in the
universe, and the iteration over it in `Spec.instFintypeU`, are therefore bounded by a count.

## Reading a structure back (`Spec.readOn`, `Spec.read`)

`Spec.readOn` reads an instance off any finite structure, given its relations as Boolean
functions and a list of its elements; `Spec.read S = readOn S.relBool (List.finRange S.card)`
for a presented structure `S`. It is total and computable:

* the number of positions is `P = #pos`, and the rank of an element is the number of
  positions before it;
* a name is `∑_{j < P} 2^j · [some position of rank j carries the bit]` (`Spec.rName`);
* the alphabet is the set of names of the `letter` elements;
* the arity is the number of `arityMark` elements, the bound the number of `kMark` elements;
* the disjuncts are the `disj` elements (in the order of the list of elements);
* the output tuple of `d` lists, for the ranks `j < P` at which `outHas d` holds at some
  position, the name written by `outBit d` at rank `j`;
* the atoms of `d` are the elements `a` with `atomOf a d`, each read as (name of `srcBit a`,
  SRE, name of `tgtBit a`);
* the SRE of `a` lists, for the ranks `j < P`, the factor `b⁺` if `plusAt a` holds at rank `j`
  (with `b` the name written by `plusBit a` at rank `j`), else the sum of the names of the
  occurrences `o` with `altOcc o a` at rank `j` if `altAt a` holds at rank `j`, else nothing.

Every choice above is a count, an existential or a set built from the relations, so the
instance read off a structure only depends on its isomorphism type, up to the order of the
disjuncts, of the atoms and of the letters of sums (`Spec.readOn_inv`); and that order does not
change the answer (`Spec.SimI.isYes_iff`).

Reading the structure written for `i` gives back `capped i`, up to the order of those lists
(`Spec.readOn_enc`); the binary names are read back exactly because the ruler is long enough
for them (`Spec.sum_testBit`).

## The problem on structures (`Spec.problem`)

`Spec.Holds M` says: for some numbering `e : M ≃ Fin n` of the elements, the instance read off
the presentation of `M` along `e` (`Spec.presOf`) is a yes-instance of `Problem.IsYes`. By the
invariance of the reader, on a finite structure this does not depend on the numbering, so it
is also "for every numbering"; infinite structures are no-instances. Isomorphism invariance is
`Spec.holds_iso`.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is the conjunction of three first-order sentences saying that `posLt` is a strict
linear order on the positions: irreflexive, transitive and total on `pos`. On such structures
the ranks of the positions are `0, …, P - 1`, each rank is the rank of exactly one position, and
bit `j` of a name is the bit written at the `j`-th position. This is the only condition: the
reader is total, every other combination of relations reads as some instance of `Problem`, and
the defects of an instance (wrong output length, empty SRE or sum, letter outside `A`) are part
of `Problem` and make it a no-instance there. The encoded structures satisfy `wfSentence`
(`Spec.wf_encoding`).

`wfSentence` is written with the library's `fo%` syntax, which elaborates to a noncomputable
term; the decoder does not evaluate it.

## Faithfulness and decoding

* `Spec.faithful : encoding.Faithful IsYes (wellFormed ⊓ problem)`: encoded structures are well
  formed, and the instance read off them is a yes-instance exactly when `capped i`, hence `i`,
  is.
* `Spec.decoding`: `dec S = some (read S)` for every presented structure (so `total` holds on
  all of them, well formed or not), and `sound` holds because the instance read off a
  presentation and the one read off any renumbering of it are equally answered.

The encoder (`Spec.encRel`, through `encoding.relBool`) and the decoder (`Spec.read`, through
`decoding.dec`) are computable definitions; the check script compiles both.

## Changes from the previous statement

The previous statement (`previous/`) was rejected by the lint of the encoder with one flag:
an *iteration bound* in `Spec.instFintypeU`, on the type `Fin (rulerLen i)`, because
`rulerLen i` was not recognized as a count. The only change is the addition of the size
certificate `Spec.Bound.rulerLen_le` (see *Size bounds*), which reuses the existing bound
`Spec.rulerLen_le_size`. The vocabulary, the problem on structures, the well-formedness
sentence, the encoder and the decoder are unchanged. The lint now raises no flag on either
side, and the decoder raised none before either.

## Other choices

* The universe is a nested sum type rather than `Fin n`, with explicit `DecidableEq` and
  `Fintype` instances (`Spec.instDecidableEqU`, `Spec.instFintypeU`).
* Positions double as the unary marks of the arity and of `k`, so these need no elements of
  their own; the reader counts every marked element, wherever it is.
* When both `plusAt` and `altAt` hold at the same rank, the reader takes the factor `b⁺`; when
  several positions share a rank (impossible on well-formed structures), their bits and marks
  are merged.
* `MainStatement` is stated exactly as requested, about `Spec.wellFormed ⊓ Spec.problem` and
  `DescriptiveComplexity.PiP 2`. It is neither proved nor assumed.
