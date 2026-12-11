# Notes on Spec.lean

Statement of Proposition 17, first sentence, of the published paper
(Kaminsky, Kimelfeld, Livshits, Naumann, Wajc, ICDT 2025): deciding whether a
(δ ≤ τ)-repair exists, given a finite metric (M, δ), a coincidence constraint
Γ, an inconsistent database D and a threshold τ, is NP-complete. The concrete
problem is `Problem.IsYes` (see Problem.NOTES.md). Spec.lean states it as

    def MainStatement : Prop := DescriptiveComplexity.NP.Complete (Spec.wellFormed ⊓ Spec.problem)

with `Spec.problem` a problem on finite structures of the vocabulary `Spec.L`,
`Spec.wellFormed` the structures satisfying the first-order sentence
`Spec.wfSentence`, `Spec.encoding` a faithful encoding of `Problem.Instance`
(`Spec.faithful`, `Spec.encoding_size`), and `Spec.decoding` a computable
decoding of the well-formed structures. The encoder and the decoder pass the
lint of `scripts/CodingLint.lean` (see "Changes from the previous statement"
at the end). Everything except `MainStatement` is
proved; no `sorry`, no axiom beyond `propext`, `Classical.choice`,
`Quot.sound`.

## The vocabulary `Spec.L`

Declared with the library's `fo_language` (symbols `rpAttr`, …; predicates
`RPAttr`, … by `fo_predicates`).

| symbol | arity | meaning |
|---|---|---|
| `attr a` | 1 | `a` is an attribute (of the signature A₁, …, A_q) |
| `point v` | 1 | `v` is a point of M |
| `cell c` | 1 | `c` is a cell of D |
| `label c a` | 2 | the label λ(c) of the cell `c` is the attribute `a` |
| `val c v` | 2 | the value D(c) of the cell `c` is the point `v` |
| `prof v P` | 2 | the element `P` is a profile allowed at `v`, i.e. in Γ(v) |
| `unit P a u` | 3 | `u` is a unit of the entry of the profile `P` at the attribute `a`; the entry is the number of its units |
| `dist x y r` | 3 | the element `r` carries the rational δ(x, y) |
| `thr r` | 1 | the element `r` carries the threshold τ |
| `neg r` | 1 | the rational carried by `r` is negative |
| `num r p` | 2 | bit `p` of the absolute value of the numerator of that rational is 1 |
| `den r p` | 2 | bit `p` of its denominator is 1 |
| `posn p` | 1 | `p` is a bit position |
| `le p p'` | 2 | the order of the bit positions (place values) |

The rational carried by `r` is `Spec.ratVal r = ± num / den`, the two numbers
read with the library's `binNum` (`Σ 2^rank` over the positions marked, the rank
of a position being the number of positions strictly below it for `le`).

## The problem on structures (`Spec.problem`, `Spec.Holds`)

`Holds A` is the conjunction of

* `IsMetricA`: for all points `x, y, z` and all elements carrying δ(x, y),
  δ(y, x), δ(x, z), δ(y, z): δ(x, y) ≥ 0, δ(x, y) = 0 iff x = y,
  δ(x, y) = δ(y, x), δ(x, z) ≤ δ(x, y) + δ(y, z) — the shape of
  `Problem.IsMetric`;
* `ThresholdPos`: τ > 0;
* `¬ SatisfiesA A val`: D violates Γ;
* `RepairExists`: there is a map `f` from the universe to itself sending every
  cell to a point within τ of its value (`WithinThreshold`: δ(D(c), f(c)) ≤ τ),
  such that the new database satisfies Γ.

`SatisfiesA A F` (`F` a relation from cells to points) reads D ⊨ Γ: for every
point `v` there is a profile `P` with `prof v P` such that, for every attribute
`a`, the number of cells labelled `a` that `F` sends to `v` equals the number
of units of `P` at `a` (both as `Set.ncard`, i.e. as sizes of marked sets).
The cells of a repair are the cells of D, with their labels, so a repair is
just a new value for each cell; this is the `List.Forall₂` of
`Problem.IsBoundedRepair`. `Problem.WellFormed` has no counterpart in `Holds`:
it is the job of the well-formedness sentence and of the encoder.

Isomorphism invariance is proved by transport along the isomorphism (ratVal,
`ncard` of the marked sets, the repair map conjugated by the isomorphism).

## Well-formedness (`Spec.wfSentence`, read as `Spec.WF`)

A first-order sentence, written with the library's `fo%` syntax; its meaning is
`Spec.realize_wfSentence`:

1. every cell has exactly one label, and it is an attribute;
2. every cell has exactly one value, and it is a point;
3. every ordered pair of points has exactly one element carrying its distance;
4. exactly one element carries the threshold;
5. `le` is a linear order on the bit positions.

These are the conditions under which a structure can be read as an instance:
1–2 make λ and D functions into the attributes and the points, 3–4 make δ and
τ well defined (so that the “for all elements carrying δ(x, y)” of `Holds`
reads a single number), and 5 makes the bit positions a sequence of place
values. Nothing else is required: an element may have several sorts, there may
be elements of no sort, the profiles and units are whatever `prof` and `unit`
say (a profile may be listed at several points; a unit may count for several
entries), and the bits of the elements carrying numbers are read as they are
(a denominator `0` reads as the rational `0`, Lean's division by zero). Every
such structure is decoded (below), so the condition is not narrower than
needed for the decoding, and the encoded structures satisfy it
(`Spec.Elem.wf`).

## The encoding (`Spec.encoding`)

`size` is `Problem.size` (`Spec.encoding_size` is `rfl`).

### Normalization (`Spec.normalize`)

The encoder first caps two numbers, each by its minimum with a bound
polynomial in the size of the instance, neither change affecting the answer
(`Spec.isYes_normalize`):

* **profile entries** are capped at `|D| + 1` (`capConstraint`): a coincidence
  profile p_E(v) of a database E with Cells(E) = Cells(D) has entries at most
  `|D|`, so a profile of Γ(v) with an entry above `|D|` is never matched, before
  or after capping, and the other profiles are unchanged;
* **the number of attributes q** is capped at the size of the instance
  (`capAttrs`): a profile of length `L` contributes more than `L` to the size,
  so if q exceeds the size, no profile can have length q; in a well-formed
  instance Γ is then empty at every point, and such an instance is a
  no-instance (D ⊭ Γ needs a point, and a repair needs a profile at that
  point); the capped instance is in the same situation.

If the capped instance is not well-formed (`Problem.WellFormed`: shape of the
matrix, one Γ-entry per point, profiles of length q, labels below q, values
below n), it is a no-instance, and the encoder writes down the empty instance
(no attribute, point or cell, τ = 0), another no-instance. This is a syntactic
check of the shapes of the input, which the instance type does not enforce; the
number of points n of a well-formed instance is the length of its matrix,
hence at most its size, while an ill-formed one may declare an n exponential in
its size.

### The universe (`Spec.Elem J S`, J the normalized instance, S its size)

One element per attribute, per point, per cell (by position), per profile of
each Γ(v) (by position), per **unit** of each profile entry, per ordered pair
of points (carrying δ(x, y)), one carrying τ, and **S bit positions**
(`Elem.posn p`, `le` the order of `Fin S`). The relations are computed by
`Spec.Elem.rel` (a `Bool`-valued `def`; the structure `Spec.Elem.str` and the
encoder's `relBool` are this function).

* **Unary** (sizes of marked sets): the number of attributes q (as the number
  of attribute elements, after the cap), the number of points n, the cells, the
  number of profiles of each Γ(v), and each **profile entry** (as the number of
  its units, after the cap at `|D| + 1`; the type of the units of an entry is
  `Fin (Spec.entry J v k a)`, where `Spec.entry` is the entry `Spec.rawEntry`
  read in J, capped once more at `|D| + 1`, a cap that leaves the entries of a
  normalized instance unchanged, `Spec.rawEntry_normalize`). Labels and
  values of cells are not
  numbers but links (`label`, `val`) to the attribute and point elements.
* **Binary**: the distances δ(x, y) and the threshold τ, as rationals: a sign
  (`neg`), the bits of `|num|` (`num`) and of `den` (`den`), for the
  numerator and denominator in lowest terms (`Rat.num`, `Rat.den`) as counted
  by `Problem.ratSize`. A unary encoding is impossible here: an instance of
  size `s` can carry a numerator or a denominator of order `2^s`, so a unary
  encoding would violate the polynomial bound `card_le`; and no cap preserves
  the answer, since the metric axioms (triangle inequality) and the
  comparisons with τ depend on the exact values.
* The number of bit positions is the size `S` of the instance: every numerator
  and denominator has at most `S` bits (`Spec.fitsAll_normalize`), and the
  positions also give `le_card` directly.

### The enumeration of the universe (`Spec.Elem.fintypeOf`)

The `Fintype` instance of the universe goes through a bijection
(`Spec.Elem.equivSumQ`) with the sum type `Spec.Elem.SumQ J S q n`

    Fin q ⊕ Fin n ⊕ Fin |D| ⊕ (Σ v : Fin n, Fin |Γ(v)|)
      ⊕ (Σ v k (a : Fin q), Fin (entry J v k a)) ⊕ (Fin n × Fin n) ⊕ Unit ⊕ Fin S

where `q` and `n` are numbers equal to the number of attributes and of points
of J (hypotheses `J.numAttrs = q`, `J.numPoints = n`; the bijection moves the
indices with `Fin.cast`). The encoder (`fintype` field of `Spec.encoding`)
passes `q = (normalize i).numAttrs`, `n = (normalize i).numPoints`,
`S = Problem.size i`, and the theorems `Spec.Bound.numAttrs` and
`Spec.Bound.numPoints` bound the first two by `Problem.size i`. The global
instance `Fintype (Spec.Elem J S)` (used in proofs) is
`fintypeOf J S J.numAttrs J.numPoints rfl rfl`.

### Size bounds

* `card_le`: with `S = Problem.size i`, the normalized instance has at most `S`
  attributes, points and cells (`Spec.Bound.numAttrs`, `Spec.Bound.numPoints`
  for the first two), at most `S` profiles per point, and entries at
  most `S + 1`; the universe has at most `8 (S + 1)^4` elements.
* `le_card`: the `S` bit positions give `S ≤ card`.

### Faithfulness (`Spec.faithful`)

`IsYes i ↔ (wellFormed ⊓ problem) (encoding.Univ i)`, through `normalize`
(answer unchanged), `Spec.Elem.wf` (the encoded structure is well-formed), and
`Spec.Elem.indexing` (for a well-formed J whose rationals fit in `S` bits and
whose profile entries are at most `|D| + 1`) + `Spec.Indexing.holds_iff`: a structure whose points,
attributes and cells are listed by the indices of a well-formed instance J, and
whose relations say what J says (`Spec.Indexing`), is a yes-instance of
`Spec.problem` exactly when J is one of `Problem.IsYes`.

## The decoding (`Spec.decoding`, `Spec.dec`)

`Spec.dec S` checks `Spec.WF` on the presentation (decidable, the universe being
`Fin S.card`); if it fails, it returns `none`; otherwise it returns
`Spec.Decode.readInst S`:

* the points, attributes and cells are listed in the order of `Fin S.card`; q
  and n are their numbers;
* the label (value) of a cell is the index of its attribute (point);
* δ(x, y) is the rational carried by the first element carrying it, τ likewise
  (by well-formedness there is exactly one); a rational is read from its sign,
  numerator and denominator bits (`numVal`, the `Finset` sum equal to `binNum`);
* Γ(v) lists the profiles `P` with `prof v P` in order, each profile as the list
  of its numbers of units at the attributes.

The instance read is well-formed, and the presentation is indexed by it
(`Spec.Decode.indexing`), so `sound` follows from the same lemma
`Spec.Indexing.holds_iff`; `total` holds since `dec` returns `some` exactly on
well-formed presentations.

## Tests

`#guard`s at the end of Spec.lean present the encoded structure of small
instances on `Fin` (`Spec.encodedPresentation`) and run the decoder on it: it
returns the normalized instance (a profile entry `7` capped to `|D| + 1 = 3`;
an instance with a short row of the matrix written down as the empty instance;
negative and fractional rationals read back exactly).

## Choices, summarized

1. Profiles and their entries are elements and sizes of marked sets (unary),
   entries capped at `|D| + 1`; q capped at the size of the instance.
2. Rationals (distances, threshold) in binary (sign, numerator, denominator),
   on as many bit positions as the size of the instance.
3. One element per ordered pair of points carries δ(x, y) (n² elements), and
   one carries τ, so that all rationals are read the same way (`ratVal`).
4. Instances that are not well-formed after capping are written down as the
   empty instance (a syntactic check of the shapes of the input).
5. The problem on structures quantifies over all elements carrying a distance
   (resp. the threshold); the well-formedness sentence makes them unique.
6. A repair is a map from the universe to itself, used on the cells only.
7. Well-formedness asks only what the decoder needs (plus the linearity of the
   order of the bit positions), not that the sorts be disjoint.
8. The universe is enumerated through a sum type whose numbers of attributes
   and of points are passed as numbers, bounded by the size of the instance
   (`Spec.Bound`), and whose numbers of units are capped at `|D| + 1` in their
   definition (`Spec.entry`).

## Changes from the previous statement

The previous statement (directory `previous/`) was rejected by the lint of the
encoder (`scripts/CodingLint.lean`), with three flags, all in the `Fintype`
instance of the universe `Spec.Elem J S`: the enumerations `Fin.fintype
J.numAttrs`, `Fin.fintype J.numPoints` and `Fin.fintype (Spec.entry J v k a)`
have bounds that the linter does not recognize as counts (the instance J is a
parameter of the instance, and a field of it, or an entry read in it, is not a
count). The decoder was not flagged and is unchanged.

The vocabulary `Spec.L`, the problem `Spec.problem` (`Spec.Holds`), the
well-formedness sentence `Spec.wfSentence`, the normalization
`Spec.normalize`, the elements `Spec.Elem` and their relations
`Spec.Elem.rel`, and the decoder `Spec.dec` are those of the previous
statement. What changed:

* **The enumeration of the universe.** The sum type `Sum' J S` and its
  bijection `equivSum` are replaced by `Spec.Elem.SumQ J S q n` and
  `Spec.Elem.equivSumQ`, where the number of attributes and the number of
  points are the parameters `q` and `n` (with the hypotheses that they are
  those of J), and the `Fintype` instance is `Spec.Elem.fintypeOf`. The
  encoder calls it on `(normalize i).numAttrs`, `(normalize i).numPoints`, and
  `Problem.size i`.
* **Size certificates.** `Spec.Bound.numAttrs` and `Spec.Bound.numPoints`:
  `∀ i, (normalize i).numAttrs ≤ Problem.size i` and the same for the number
  of points (both were already part of the proof of `card_le`).
* **The units of an entry.** `Spec.entry J v k a` is now the entry
  `Spec.rawEntry J v k a` (the previous `entry`) capped at
  `J.cells.length + 1`. On a normalized instance this changes nothing, since
  the normalization already caps the entries there (`Spec.rawEntry_normalize`),
  so the encoded structures are those of the previous statement;
  `Spec.Elem.indexing` takes this bound as a hypothesis.
