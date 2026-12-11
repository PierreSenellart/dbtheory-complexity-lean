# Notes on `Spec.lean`

`Spec.lean` states Corollary 11 of Standke, Tziavelis, Gatterbauer, Kimelfeld, *The
Importance of Parameters in Ranking Functions*. The corollary covers EXP⟨r_Sum, e⟩ for
e ∈ {e_kτ, e_Ham, e_pos, e^k_top} with M written in binary. Here Π is the uniform distribution
on {0,1}^m. The statement is about the problems on finite structures of the
DescriptiveComplexity library. The concrete problem, and the natural number N standing for the
rational expected value, are those of `Problem.lean` (see `Problem.NOTES.md`). They are not
changed here.

## Declarations

| Lean | Role |
|---|---|
| `Spec.matrixLang`, `Spec.L q` | The vocabulary, the same for every `q` (`L q` is an `abbrev` for `matrixLang`), with its `IsRelational` instance. |
| `Spec.aScore`, `Spec.aRank`, `Spec.aCount` | The number of `Problem.count`, stated for abstract rows `R` (with a strict order for tie-breaking), abstract columns `C`, rational entries, and a set of selected rows. |
| `Spec.sInt`, `Spec.sVal`, `Spec.sCount` | The same number read off a structure. |
| `Spec.problem q` | The counting problem: `sCount`. Its isomorphism invariance is `sCount_congr`. |
| `Spec.wfSentence q`, `Spec.wellFormed q`, `Spec.WF` | The well-formedness sentence (the same for every `q`), the decision problem `DecisionProblem.ofSentence (wfSentence q)`, and the same condition as a Lean proposition (`realize_wfSentence`). |
| `Spec.enc`, `Spec.encoding q`, `Spec.encoding_size` | The encoder (the same for every `q`) and the proof that its size is `Problem.size`. |
| `Spec.faithful q` | `count q I = (problem q).restrict (wfSentence q)` on the encoding of every instance `I`. |
| `Spec.dec`, `Spec.decoding q` | The decoder and the bundled `CountDecoding`. |
| `MainStatement` | `∀ q, SharpP.OneCallHard ((problem q).restrict (wfSentence q))`, exactly as required. It is stated, not proved. |

## The vocabulary

| Symbol | Arity | Meaning |
|---|---|---|
| `row` | 1 | the element is a row of M |
| `col` | 1 | the element is a column of M |
| `pos` | 1 | the element is a bit position |
| `sel` | 1 | the element is the row i of the local effects e_pos and e^k_top |
| `le` | 2 | a linear order. Read on the rows, it is the row index, which breaks ties in r_Sum. Read on the bit positions, it gives the place values. |
| `numNeg`, `denNeg` | 2 | `(r, c)`: the numerator a, resp. the denominator b, of the entry of row r and column c is negative |
| `numBit`, `denBit` | 3 | `(r, c, p)`: the bit of place value 2^rank(p) of \|a\|, resp. \|b\|, is 1 for the entry of row r and column c. Here rank(p) is the number of bit positions below p. |

## The encoding of an instance `I`

Let n = `numRows I` and `maxLen I` = the length of the longest row.

- **Universe**: `Fin n ⊕ Fin (maxLen I) ⊕ Fin (size I)`. This means one element per row, one per
  column, and `size I` bit positions.
- **Order `le`**: the rows by index, then the columns by index, then the bit positions by place
  value. Concretely, `key` maps row t to t, column j to n + j, and position p to
  n + maxLen + p, and `le` compares keys.
- **Entries**: the entry (a, b) of row t, column j is written as follows:
  - `numNeg`/`denNeg` hold when a < 0, resp. b < 0;
  - `numBit (t, j, p)` holds when bit p of |a| is 1, and likewise `denBit` for |b|.

  The sign and magnitude follow the paper's encoding of a rational as a pair (a, b) of binary
  integers ("sign bit plus bits of the absolute value", as in `Problem.size`). The pair is
  stored as given: it is not reduced, and negative denominators are kept.
- **Row number i**: `sel` marks the row of number i, that is, the row with i − 1 rows before it
  in the order. If i ∉ {1, …, n}, no row is marked.

### Choices in the encoding

1. **Binary numbers, not unary.** The entries must be in binary. The corollary is about M
   written in binary, and `Problem.size` counts the bit lengths, so the size bounds forbid a
   unary encoding: a universe with |a| elements is exponential in the size. All numbers share
   one block of bit positions, read with the library's `binNum` (`DescriptiveComplexity.Numbers`).
   There are `size I` positions, which is enough because every |a| and |b| is below
   2^(size I): their bit length is at most `intBits ≤ size I`.
2. **The row number i is a marked row, not a binary number.** In the problem, i matters only
   through the row it names. That row is marked, and i is the number of rows up to and including
   it, so i is written in unary along the order.

   An i outside {1, …, n} names no row. `Problem.count` is then 0 for the local effects and
   ignores i for the global ones. Such an i is written as "no row marked", which is what i = 0
   gives as well. This is the capping the task allows: the number is replaced, without changing
   the answer, by a value that fits the instance.

   Writing i as the size of a marked set is ruled out: an i > n would then have to be
   distinguished from i = n, and the instance has no room for n + 1 marked rows. The marked row
   is stored for every effect function, including e_kτ and e_Ham, which ignore it. This lets one
   vocabulary and one encoding serve all values of `q`.
3. **Columns = the longest row.** The column count is `maxLen I`, not `numCols I` (the length
   of the first row). A row shorter than the longest one then has missing entries. These are
   written as (0, 0): no sign and no bit. So a ragged matrix and a zero denominator both show up
   in the structure the same way, as an entry with a zero denominator, and the well-formedness
   sentence rules this out.

   No further relation is needed to mark malformed instances. On a well-formed instance,
   `maxLen I = numCols I`.
4. **One linear order on the whole universe.** One relation orders the rows (tie-breaking in
   r_Sum is "lower row index first") and the bit positions (place values). It also orders the
   columns, but that order is never read: the count does not depend on the order of the columns.
5. **Size**: `encoding_size` is `rfl`, since the declared size is `Problem.size`. The universe
   has n + maxLen + size elements. Every row contributes at least 1, and at least its length, to
   `Problem.size`, so n ≤ size and maxLen ≤ size. Hence
   `size ≤ card ≤ 3·size`, and both polynomial bounds of `Encoding` are linear.
6. **Computability**: `encRel` is a plain computable function (`Bool`-valued pattern matching),
   and so is the decoder. Both were run on the worked example of `Problem.NOTES.md` (with
   negated entries), in a scratch file that is not part of the project:
   - `count` gives 6 for e_kτ, 6 for e_Ham, and 13 for e_pos with row 4;
   - decoding the encoding of an instance with i ∈ {1, …, n} gives the instance back;
   - an instance with i out of range decodes with i = 0;
   - a ragged matrix, or one with a zero denominator, is not well-formed and does not decode.

## The problem on structures

`sCount A q` is `aCount q` applied to the following data of A:
- the rows `{a // row a}`, with the strict order `le a b ∧ a ≠ b`;
- the columns `{a // col a}`;
- the selected rows `sel`;
- the entries `sVal r c = sInt(numNeg r c, numBit r c) / sInt(denNeg r c, denBit r c)`, where
  `sInt` is the signed value of `binNum le pos`.

`aCount` follows `Problem.count` line by line:
- a vector u ∈ {0,1}^m is a map from columns to `Fin 2`;
- `aScore` is the Sum score ∑_c u_c·M[r][c];
- `aRank` is 1 + the number of rows with a smaller score, or an equal score and a smaller index;
- π₀ is the ranking under the weights 1.

For each effect function:
- **e_kτ**: the sum over u of the number of ordered pairs of rows with π₀(r) < π₀(r′) and
  π_u(r) > π_u(r′);
- **e_Ham**: the sum over u of the number of rows with π_u(r) ≠ π₀(r);
- **e_pos**: the sum over u of π_u(i), summed over the selected rows (at most one on
  well-formed structures);
- **e^k_top**: the number of u for which a selected row has π_u(i) ≤ k.

These are the natural numbers N of `Problem.NOTES.md`, which determine the rational expected
value and are determined by it in polynomial time:
- for e_kτ and e_Ham, V = N / 2^m;
- for e_pos, V = N / 2^m − π₀(i);
- for e^k_top, V = N / 2^m − 1[π₀(i) ≤ k].

`aCount` is defined for arbitrary types, with `finsum` and `Nat.card`. Isomorphism invariance
is one transport lemma (`aCount_congr`), which says the count depends only on the rows, the
columns, the order, the selected rows and the entries up to renaming. The same lemma relates a
structure to the instance encoded in it or decoded from it, and `count_eq_aCount` identifies
`aCount` on `Fin n`, `Fin m` with `Problem.count` on well-formed instances.

On structures that are not well-formed, `problem q` still returns a number. For example, a zero
denominator gives the value x / 0 = 0 of Lean's rationals, and several selected rows give a sum.
Only the restriction `(problem q).restrict (wfSentence q)` enters `faithful` and
`MainStatement`, and it is 0 on those structures.

## Well-formedness

`wfSentence q` (the same for every q; `WF` is its meaning, by `realize_wfSentence`) says:
1. `le` is a linear order: reflexive, transitive, antisymmetric and total;
2. every element is exactly one of a row, a column and a bit position;
3. a selected element is a row, and at most one element is selected;
4. `numNeg`, `denNeg` relate a row to a column, and `numBit`, `denBit` relate a row, a column
   and a bit position;
5. every entry has a nonzero denominator: for every row r and column c, some bit position p has
   `denBit(r, c, p)`.

Conditions 1, 3 (at most one selected row) and 5 are what the decoder needs:
- the rows need an order for tie-breaking;
- `Problem.Instance` has a single row number;
- a zero denominator makes `Problem.count` return 0.

Conditions 2, 3 (selected ⇒ row) and 4 make the well-formed structures exactly those shaped
like encodings. The encoding of an instance is well-formed exactly when the instance is
(`enc_wf`, `wellFormed_of_enc`). This means:
- the rows all have the same length;
- every denominator is nonzero.

A row number out of range does not make an instance malformed in this sense. It is written as
"no selected row", and `count` is then 0 for the local effects on both sides.

## The decoder

`dec S` first decides `WF` on the presentation (a finite check over `Fin S.card`). If it fails,
`dec S` returns `none`; otherwise it returns `decInst S`:
- **rows**: the rows of S, sorted by `le` (`List.mergeSort`);
- **columns**: the columns of S, in the order of `Fin S.card`. Any order would do, since the
  count does not depend on it;
- **matrix**: one row per row of S, whose entries are the pairs (a, b) read off the signs and
  the bits (`numB` computes `binNum` as a finite sum);
- **row number**: 1 + the index of the selected row in the sorted list of rows, or 0 if no row
  is selected.

`dec_sound` shows that the decoded instance has the count of the presentation, under the
unrestricted `problem q`. `dec_total` shows that every well-formed presentation decodes. A
well-formed structure with no rows decodes to the empty matrix, whose count is 0, like the count
of the structure, even if it has columns.

## Checks

`scripts/check.sh` prints `CHECK PASSED`. Everything except `MainStatement` is proved without
`sorry`, and the only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The
encoder and the decoder are compiled.
