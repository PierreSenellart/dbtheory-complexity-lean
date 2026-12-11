# Notes on `Spec.lean`

`Spec.lean` states Theorem 16 of *The Importance of Parameters in Ranking Functions*
(Standke, Tziavelis, Gatterbauer, Kimelfeld) over finite structures. The theorem: for
`e = e_md` and `r ∈ {r^asc_Max, r^dsc_Max, r_Sum, r_Lex}`, `EXP⟨r, e⟩` is FP^#P-hard, even for
0/1 matrices and the uniform distribution on `{0,1}^m`. The result is stated as

    def MainStatement : Prop :=
      ∀ q, DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))

with one problem per ranking function `q : Problem.Param`. The statement is not proved or
assumed anywhere. Everything else is proved in full: the size bounds, `encoding_size`,
`faithful`, and the decoder's soundness and totality. `scripts/check.sh` prints
`CHECK PASSED`, and the axioms used are only `propext`, `Classical.choice` and `Quot.sound`.

## The number computed

The paper's value is the rational `E = E_{u∼Π}[e_md(r(M ◦ u))]`. As in `Problem.NOTES.md`,
the problem computes the natural number `N = Problem.count q M = Σ_{u ∈ {0,1}^m}
e_md(q(M ◦ u))`. The two determine each other through `E = N / 2^m` and `N = 2^m · E`, and both
directions take polynomial time (`m` is at most the size of the instance). On structures, the
count is the same number, read off the structure (see "The problem on structures").

## The vocabulary `L q`

`L q` is the same for all four ranking functions. It is a relational language with the
symbols of `MatRel`:

| symbol  | arity | meaning on the encoding of a matrix                         |
|---------|-------|-------------------------------------------------------------|
| `row`   | 1     | the element is a row; the other elements are the columns    |
| `rowLt` | 2     | row `i` comes before row `i'` (`i < i'`)                    |
| `colLt` | 2     | column `j` comes before column `j'` (`j < j'`)              |
| `cell`  | 2     | row `i` has an entry in column `j`                          |
| `one`   | 2     | the entry of row `i` in column `j` is `1`                   |

The `IsRelational` instance is the usual one (no function symbols). `rowSym`, …, `oneSym`
name the symbols, and `IsRow`, `RowLt`, `ColLt`, `Cell` and `One` read them off a structure.

Why the orders are part of the vocabulary: the count depends on the order of the rows, since
ties are broken by row index (`Problem.precedes`). For `r_Lex` it also depends on the order of
the columns. A structure without these orders would not determine the instance's count.

## The encoding (`encoding q`)

- **Universe**: `Univ M = Fin n ⊕ Fin w`, with one element per row (`inl i`) and one per
  column (`inr j`). Here `n` is the number of rows and `w = width M` is the length of the
  longest row (`0` if there are no rows). On a matrix, `w` is the number `m` of columns.
- **Relations** (`encRel`, computable, `Bool`-valued):
  - `row(x)` iff `x` is an `inl`.
  - `rowLt(inl i, inl i')` iff `i < i'`.
  - `colLt(inr j, inr j')` iff `j < j'`.
  - `cell(inl i, inr j)` iff `j < length of row i`.
  - `one(inl i, inr j)` iff that entry is `true`; `entry` returns `false` where there is no
    entry.
  - Every other tuple is in no relation.
- **Lists of rows of different lengths.** `Problem.Instance` is a list of lists, so it can be
  ragged. These inputs are not matrices, and `Problem.count` is `0` on them. The encoding uses
  `w` = the longest row and marks only the existing positions with `cell`, so it records
  exactly the given list. Such an encoding fails `cell_total` in the well-formedness sentence,
  so the restricted problem gives it count `0`, matching `Problem.count`. The proof that the
  encoding of `M` satisfies `wfSentence` exactly when `Problem.WellFormed M` holds is
  `enc_WF` / `wellFormed_of_enc_WF`.
- **Size.** `size = Problem.size` (`encoding_size` is `rfl`), which is
  `Σ (row length + 1) + 1 = n·m + n + 1` on a matrix. The universe has `n + w` elements.
  - `card_le`: `n + w ≤ size + 1`, because `w ≤ Σ lengths` (a row is no longer than the total).
  - `le_card`: `size ≤ (n + w + 1)²`, because `Σ lengths ≤ n·w`.
  - Both bounds hold for every list, ragged ones included.
- **Numbers.** The instance contains no numbers: the entries are bits, and `m` and `n` are the
  number of column and row elements. So there is nothing to write in unary and nothing to
  cap. The counted number `N` is the output, not part of the input.
- **Computability.** `encRel` is a plain `def`. `CheckSpec.lean` compiles
  `(encoding q).relBool`, and a sanity test (not part of the deliverable) evaluated the round
  trip encode → present → decode on small matrices.

## The problem on structures (`problem q`)

`problem q` is defined directly on structures, not through the decoder. On a finite
structure `A`, the count is:

- **Rows and columns.** The rows are the elements satisfying `row`; the columns are all other
  elements.
- **Weight vectors.** A weight vector `u ∈ {0,1}^m` is a map `u : A → Bool` that is `false` on
  the rows. Only its values on the columns are read. `countFin` sums over these maps, which
  are in bijection with `{0,1}^m`.
- **Weighted entry.** `Wt u a c` holds iff `one(a, c)` holds and `u c = true`. This is the
  entry of row `a` in column `c` of `M ◦ u` (all entries are 0 or 1).
- **Scores and order**, by ranking function (`AheadBy`):
  - `r^asc_Max`: row `a` is strictly ahead of row `b` iff `a` has no `1` and `b` has one.
  - `r^dsc_Max`: the reverse.
  - `r_Sum`: compare the number of `1`s (`sumScore`).
  - `r_Lex`: at the first column (along `colLt`) where the two rows differ, `a` has `0` and
    `b` has `1` (`LexBefore`).

  For `Max`, this uses the fact that the maximum of a 0/1 row is `1` if the row has a `1`, and
  `0` otherwise. When `m = 0`, every row's maximum is `⊥`, so all rows tie; the rule above
  gives the same result, since no row has a `1`. In all cases the order is the same as
  comparing the maxima.
- **Ranking.** `Precedes u b a` holds if `b` is strictly ahead of `a`, or if the two tie and
  `rowLt(b, a)`. This is the paper's tie-breaking by row index. `rank u a` is one plus the
  number of rows preceding `a`.
- **Effect.** `effect u` is the maximum over rows of `|rank u a − rank 1 a|`. Here `1` is the
  all-ones weight vector, which gives the original order `π₀ = r(M)`. With no rows, the effect
  is `0`.
- **Count.** `countFin` is the sum of `effect u` over all weight vectors. `countOf` is
  `countFin` on finite structures and `0` on infinite ones, since `CountingProblem.Count` is
  defined on every structure.

**Invariance under isomorphism** (`problem.iso_invariant`) is proved by transporting each
ingredient along the isomorphism (`countFin_e` and the lemmas before it).

**Agreement with `Problem.count`.** The link is `countFin_eq_count`. Take a finite structure
whose rows and columns are enumerated by a bijection `σ : Fin n ⊕ Fin m ≃ A`, where `σ`
follows `rowLt` and `colLt` and `one` matches the entries of a matrix `M`. Then its
`countFin` equals `Problem.count q M`. The proof runs through bit vectors:

- `AheadVec` restates `Problem.ahead` on 0/1 rows.
- `rowMax_lt`, `rowSum_ofFn` and `lexLt_ofFn` handle Max, Sum and Lex.
- `weightRow_eq` rewrites the rows of `M ◦ u`.

`faithful` and the decoder both use this lemma.

## Well-formedness (`WF`, `wfSentence q`, `wellFormed q`)

`wfSentence q` is a first-order sentence: a conjunction of twelve clauses written with `fo%`.
`realize_wfSentence` proves that its models are exactly the structures satisfying the
`Prop`-structure `WF`:

1. `cell` only relates a row to a column.
2. Every row has an entry in every column (`cell` is total on rows × columns).
3. `one` only holds where `cell` holds.
4. `rowLt` only relates rows, and is a strict linear order on them (irreflexive, transitive,
   total).
5. `colLt` only relates columns, and is a strict linear order on them.
6. If there is a column, there is a row.

On a well-formed structure, the "typing" clauses (`cell`, `one`, `rowLt` and `colLt` only on
the right sorts) and clause 6 make it isomorphic to the encoding of exactly one matrix.
Clause 6 is there because the encoding of the empty list of rows has no columns.
`wellFormed q` is `DecisionProblem.ofSentence (wfSentence q)`. The semantics never read
`cell`; it is only used by the well-formedness condition, to tell matrices apart from ragged
lists.

## The decoder (`decoding q`)

`decode S` is computable. It returns `none` unless the presented structure satisfies `WFB S`,
which is `WF` written with the presentation's `Bool` tables and decided by brute force over
`Fin S.card`. On a well-formed structure, it reads off the matrix as follows:

- The row of index `i` is the row with exactly `i` rows before it along `rowLt` (`rowPos`);
  columns are indexed the same way along `colLt` (`colPos`).
- `decodeMat S` is the `nRows × nCols` matrix whose entry `(i, j)` is `one` at that row and
  column (`decEntry`).

Soundness and totality:

- **Soundness.** In the proof, the positions give the bijection `layout` (from `posEquiv`,
  numbering a strictly linearly ordered set by position). `countFin_eq_count` then gives
  `Problem.count q (decodeMat S) = problem q (Fin S.card)`. The decoded list is a matrix, and
  if it has no rows, clause 6 forces it to have no columns, so `numCols` agrees with
  `nCols`.
- **Totality.** Well-formed presentations decode, because `WFB S ↔ WF q (Fin S.card)`
  (`wfb_iff`).

`CheckSpec.lean` compiles `(decoding q).dec`.

## Other choices

- **Order relations.** The orders are strict (`rowLt`, `colLt`), not reflexive, and are typed
  to their sort. This makes the encoding of a matrix the unique well-formed representative of
  its isomorphism class.
- **Universe size.** There is no extra element. The encoding of the empty matrix is the empty
  structure, whose count is `0` (as is `Problem.count` of `[]`). The decoder is only required
  to handle nonempty structures. Every nonempty well-formed structure has a row, so it decodes
  to a nonempty list of rows.
- **Shared vocabulary.** All four values of `q` use the same vocabulary, sentence, encoding and
  decoder. Only the ranking order (`AheadBy q`) depends on `q`.
