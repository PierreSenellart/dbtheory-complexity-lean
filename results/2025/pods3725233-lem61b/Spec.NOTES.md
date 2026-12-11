# Notes on Spec.lean

`Spec.lean` restates the concrete problem of `Problem.lean` (is `δ̂ ∉ Δ(DC)`?) and its
promise (`λ δ̂ ∈ Δ(DC)` for some real `λ > 1`) on finite structures. It also gives an
encoding of `Problem.Instance` into such structures and a computable decoding back. The
result is stated as `MainStatement`, which is left unproved, as the task requires.
Everything else is proved: the encoding's size bounds, `encoding_size`, `faithful`,
`decoding` (with its `sound` and `total` fields), `promise_faithful` and `promise_sound`.

## Vocabulary `Spec.L`

It is declared with the library's `fo_language`, so it is relational. It has nine symbols:

| symbol | arity | meaning |
| --- | --- | --- |
| `var` | 1 | the element is a variable of `[n]` |
| `entry` | 1 | the element is a degree constraint of `DC`, together with its coordinate of `δ̂` |
| `posn` | 1 | the element is a bit position |
| `le` | 2 | the order that gives the bit positions their place values |
| `inX e v` | 2 | variable `v` is in the set `X` of constraint `e` |
| `inY e v` | 2 | variable `v` is in the set `Y` of constraint `e` |
| `bitC e p` | 2 | bit `p` of the bound `2^c` of `e` is 1 |
| `bitN e p` | 2 | bit `p` of the numerator of `δ̂_e` is 1 |
| `bitD e p` | 2 | bit `p` of the denominator of `δ̂_e` is 1 |

Numbers are read with the library's `DescriptiveComplexity.binNum`. A bit position `p` has
place value `2^r`, where `r` is the number of bit positions strictly below `p` in `le`. This
is the same convention as the catalog's binary-weighted problems (`Language.binWeights`).

## The encoding (`Spec.encoding`)

For an instance `I` with `n` variables and `k = I.entries.length` degree constraints, the
universe `EncUniv I` is `Fin n ⊕ Fin k ⊕ Fin (Problem.size I)`:

- **Variables, in unary.** There is one element per variable. The number `n` is therefore
  written in unary, as the size of the marked set `var`. This is allowed because
  `Problem.size` counts `n` in unary.
- **One element per degree constraint (entry).** Its sets `X` and `Y` are the rows of
  `inX` and `inY`.
- **`Problem.size I` bit positions.** For each entry, the bound `2^c`, the numerator and
  the denominator are written in binary on these positions (`Nat.testBit`). The position of
  index `p` has weight `2^p`.
- **The order `le`** is the linear order of `encRank`: variables first, then entries, then
  bit positions, each group in index order. Only its restriction to the bit positions
  matters for the semantics.

### Why the three numbers are in binary, and not unary or capped

- `Problem.size` counts only the bit length (`Nat.size`) of each number. A unary encoding
  of the numerator, the denominator or the bound would put a universe of size up to `2^size`
  on an instance of size `size`. That breaks `card_le`.
- Capping (replacing a number by its minimum with a polynomial bound) would change the
  answer for each of the three numbers, so it is not used:
  - The numerator and denominator fix the rational coordinate `δ̂_i` exactly. Whether
    `δ̂ ∈ Δ(DC)` depends on that exact value. For example, `1/2 + 1/2 ≥ 1` holds, but it
    fails once one coordinate is lowered by `2^{-m}` for a large `m`.
  - The bound `2^c` does not appear in `Δ(DC)`. It does matter for `Problem.WellFormed`,
    though: that requires `bound ≥ 1` and requires the triples `(X, Y, bound)` to be pairwise
    distinct. Capping could merge two distinct bounds and turn a yes-instance into a
    non-well-formed one.
- Every number of an entry has bit length at most `Problem.size I`. So `Problem.size I`
  positions are enough, and each number is read back exactly (`Enc.boundOf_entryPt`,
  `Enc.numOf_entryPt`, `Enc.denOf_entryPt`).

### Size bounds

The universe has `n + k + size` elements, with `n ≤ size` and `k ≤ size` (each entry
contributes at least `1` to `Problem.size`). This gives:

- `card_le`: `card ≤ 3 · (size + 1)`;
- `le_card`: `size ≤ card + 1`.

Both bounds are linear. `encoding.size` is `Problem.size` by definition, so `encoding_size`
is `rfl`.

The encoder `encRel` is a plain computable `def`. It is exercised at the end of `Spec.lean`:
`present` lays an encoded instance out on `Fin`, and a `#guard` checks that decoding it
gives back the original instance (`sample`).

## Well-formedness (`wfSentence`, `wellFormed`)

`wfSentence` is a first-order sentence. It contains only the structural conditions that
every encoded instance satisfies:

- `le` is a linear order (reflexive, transitive, antisymmetric, total);
- every element has exactly one of the sorts `var`, `entry`, `posn`;
- `inX` and `inY` relate entries to variables;
- `bitC`, `bitN` and `bitD` relate entries to bit positions.

`encoding_wellFormed` proves that every encoded instance satisfies it.

The instance-level conditions of `Problem.WellFormed` (`X ⊆ Y`, `bound ≥ 1`, `den ≥ 1`,
constraints pairwise distinct) are **not** in `wfSentence`. They are part of `problem`, just
as `Problem.IsYes` contains `Problem.WellFormed`. They cannot be in `wfSentence`:
`promise_faithful` requires the encoding of every instance satisfying `Problem.Promise` to be
well-formed. Some such instances violate `Problem.WellFormed`; for example, every instance
with `n = 0` satisfies the promise, because `Δ(DC)` is then the nonnegative orthant.

## The problem and the promise on structures

Both are defined directly on the relations of an arbitrary structure `A`, with no reference
to an encoding:

- `boundOf`, `numOf`, `denOf`: the three numbers of an entry, read by `binNum`.
  `deltaOf a = numOf a / denOf a` as a real number. Division by `0` gives `0`, as in
  `Problem.Instance.deltaHat`.
- `SWellFormed A` is the counterpart of `Problem.WellFormed`. Every entry has
  `X ⊆ Y` among the variables, `boundOf ≥ 1` and `denOf ≥ 1`. Two entries with the same
  `X`, the same `Y` (as sets of variables) and the same bound are equal.
- `SDelta A δ` is the counterpart of `Problem.Delta`. Here `δ ≥ 0` on the entries, and for
  every set `V` of variables that misses at least one variable (i.e. `V ⊊ [n]`),
  `∑ᶠ` of `δ` over the entries with `X ⊆ V` and `Y ⊈ V` is at least `1`. Membership in
  `X` and `Y` is only considered among the variables.
- `problem` is `SWellFormed A ∧ ¬ SDelta A deltaOf`.
- `promise` is `∃ λ > 1, SDelta A (λ · deltaOf)`.

Isomorphism invariance is proved by transporting each relation and each `binNum` along the
isomorphism.

These definitions read every structure in exactly the same way the decoder does, whether or
not it is well-formed. Elements of the wrong sort, and relation tuples whose arguments have
the wrong sorts, are ignored by both. As a result, the decoder is sound on all presentations,
not only on well-formed ones.

## The link between structures and instances (`Reads`)

`Reads I fv fe` says three things:

- `fv` lists the variables of a structure without repetition;
- `fe` lists its entries without repetition;
- along these lists, the structure carries the instance `I`. That is, the `j`-th constraint
  of `I` has the `X`, `Y` and numbers of `fe j`, where variable `v` corresponds to `fv v`.

`Reads.isYes_iff` and `Reads.promise_iff` show that, under `Reads`, `Problem.IsYes I` and
`Problem.Promise I` are equivalent to `problem` and `promise` on the structure. Two
consequences follow:

- **Faithfulness.** The encoding reads its own instance along the index order
  (`Enc.reads`). This gives `faithful` and `promise_faithful`, together with
  `encoding_wellFormed`.
- **Decoder soundness.** The decoder's output is read along the order of `Fin S.card`
  (`Dec.reads`). This gives the `sound` field of `decoding`, and `promise_sound`.

## The decoding (`Spec.decoding`)

`Dec.decode` is a computable function from a presentation `S` to an instance:

- `vars S` and `ents S` are the elements marked `var` and `entry`, in the index order of
  `Fin S.card`. The instance has `(vars S).length` variables.
- The `j`-th degree constraint is built from the `j`-th listed entry:
  - its `X` and `Y` are the listed variables related to it by `inX` and `inY`;
  - its three numbers are computed by `numB`, a `Finset` sum of `2 ^ rankB p` over the
    positions `p` holding a `1` bit. `rankB p` counts the positions strictly below `p` in
    `le`. This sum equals `binNum` (`Dec.numB_eq`).

The decoder returns `some` on every presentation, so `total` holds trivially. It lists the
entries and variables in the order of `Fin`, not of `le`. The order of the constraints and
the numbering of the variables do not affect the answer or the promise, and this is what
`Reads` checks.

## `MainStatement`

`MainStatement` is the given top-level definition, written verbatim. It contains no other
choices.
