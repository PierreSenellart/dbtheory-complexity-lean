# Notes on `Spec.lean`

Result: Theorem 12, first claim, with `k` a parameter (Standke, Tziavelis, Gatterbauer,
Kimelfeld, ICDT 2026): for `r ∈ {r^asc_Max, r_Sum, r_Lex}` and a fixed `k ≥ 1`, the problem
`EXP⟨r, e^k_top⟩` on `{0,1}`-matrices with the uniform distribution on `{0,1}^m`.
`Problem.lean` defines the concrete problem. It asks for the natural number
`count = ∑_{u ∈ {0,1}^m} (1 + e^k_top(i, r(M ∘ u))) = 2^m · (E + 1)`, from which the rational
value is `E = count / 2^m − 1` (see `Problem.NOTES.md`). `Spec.lean` states the result with the
DescriptiveComplexity library.

## Declarations

| Lean | What it is |
|---|---|
| `Language.rankedMatrix` (prefix `rm`) | the relational vocabulary, declared with `fo_language` |
| `Spec.L q` | `Language.rankedMatrix` for every `q` (an `abbrev`), with its `IsRelational` instance |
| `Spec.problem q` | the counting problem on structures, defined natively on the structure (below) |
| `Spec.wfSentence q`, `Spec.wellFormed q` | the first-order well-formedness sentence, and `DecisionProblem.ofSentence` of it |
| `Spec.encoding q`, `Spec.encoding_size q` | the encoding of `Problem.Instance`, whose size is `Problem.size` (by `rfl`) |
| `Spec.faithful q` | `CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q))` |
| `Spec.decoding q` | the `CountDecoding` of the well-formed structures |
| `MainStatement` | the dictated claim, `∀ q, SharpP.OneCallHard ((problem q).restrict (wfSentence q))` |

Everything except `MainStatement` is proved, with no `sorry` and only the standard axioms.
`MainStatement` is neither proved nor assumed. The encoder (`Spec.encRel`, the `relBool` of the
encoding) and the decoder (`Spec.decode`) are plain computable `def`s.

## The vocabulary and the encoding

An instance is a matrix `M ∈ {0,1}^{n×m}` (a list of `n` rows of `Bool`) and a row number `i`.
The universe of its structure is `Spec.Univ x = Fin n ⊕ Fin m ⊕ Fin (junk x)`: the rows, the
columns, and junk elements, which only ill-formed instances have (see below). The relations:

| symbol | arity | meaning on the encoding of `x` |
|---|---|---|
| `row` | 1 | the element is a row (`inl j`) |
| `col` | 1 | the element is a column (`inr (inl c)`) |
| `rowLt` | 2 | two rows, the first with a smaller index (`inl j`, `inl j'`, `j < j'`) |
| `colLt` | 2 | two columns, the first to the left (`c < c'`) |
| `one` | 2 | a row and a column whose entry of `M` is `1` |
| `upto` | 1 | the rows of index `1, …, i` (that is, `inl j` with `j < i`, indices from `0`) |

Choices:

- **The order of rows and columns is part of the structure.** The ranking breaks ties by row
  index, and `r_Lex` reads the columns left to right, so both index orders are needed. They are
  two strict linear orders, `rowLt` on the rows and `colLt` on the columns. Elements of different
  sorts are not compared.
- **The row number `i` is in unary, as the size of a marked set.** `upto` marks the first `i`
  rows, so `i` is the number of marked elements and the selected row is the last marked one.
  On a well-formed instance `1 ≤ i ≤ n`, so the marked set always fits inside the rows and no
  capping is needed. Unary is also cheap here: `i ≤ n` costs at most `n` marks, while the size
  already counts `n`.
- **Entries are a binary relation.** `one(a, c)` holds when the entry is `1`; entries are in
  `{0, 1}` by the definition of the instance type.
- **The distribution `Π` is not encoded.** It is the uniform distribution on `{0,1}^m`, fixed
  by the result and determined by the set of columns. Its encoding still counts in
  `Problem.size` (`2m`, from `Problem.lean`).
- **`k` and `r` are not encoded.** They form the fixed part `q`. The vocabulary is the same for
  every `q`; only the problem (`problem q`) depends on `q`.
- **Ill-formed instances.** An instance whose rows do not all have `m` entries, or whose row
  number is not in `{1, …, n}`, has `Problem.count = 0`. Its universe gets
  `junk x = Problem.size x ≥ 1` extra elements that are neither rows nor columns. Such a
  structure violates the first clause of `wfSentence`, so the restricted problem gives `0`, as
  `Problem.count` does. The rows and columns of an ill-formed instance are still written (with
  `numCols` from the first row and entries read with defaults), but they do not matter.
- **Size bounds.** `Problem.size x = Σ|rows| + n + 2m + bitlength(i) + 1`. Encoded universe:
  `n + m` elements for a well-formed instance, and `n + m + size x` for an ill-formed one.
  - `card ≤ 3 · (size + 1)`, since `n, m ≤ size` (`card_le`, linear).
  - `size ≤ (card + 1)^2` (`le_card`): on a well-formed instance `Σ|rows| = n·m` and
    `bitlength(i) ≤ i ≤ n`, and on an ill-formed one `card ≥ size`.

## Well-formedness (`wfSentence`)

A conjunction of 13 first-order clauses (written with the library's `fo%` syntax), whose meaning
is `Spec.WF` (`realize_wfSentence`):

1. every element is a row or a column, and not both;
2. `rowLt` relates rows only; `colLt` relates columns only; `one` relates a row to a column;
   `upto` holds of rows only;
3. `rowLt` is irreflexive, transitive and total on the rows (a strict linear order); likewise
   `colLt` on the columns;
4. `upto` is nonempty and closed downwards under `rowLt`.

These are exactly the structures isomorphic to the encoding of a well-formed instance. The
orders number the rows `0, …, n−1` and the columns `0, …, m−1`. The downward-closed nonempty set
`upto` is then the first `i ≥ 1` rows, with `i ≤ n`. The sentence does not require `m ≥ 1`
(`m = 0` is allowed, as in `Problem.lean`). `n ≥ 1` follows from `upto` being nonempty.

## The problem on structures (`problem`)

It is defined directly on the structure, not through a decoding. For a structure `A`:

- `Cols A` is the set of columns. A weight vector is `u : Cols A → Bool` (`Weights A`), standing
  for `u ∈ {0,1}^m`.
- `WOne u a c`: the entry of `M ∘ u` at row `a` and column `c` is `1`, that is, `one(a, c)` and
  `u c`.
- `StrictlyBefore r u a b` is the order that defines `r` on `{0,1}`-rows, before tie-breaking:
  - `r^asc_Max`: `a` has no `1` and `b` has a `1`. On `{0,1}` rows this is "max of `a` < max of
    `b`"; when `m = 0` no row has a `1` and all rows are tied, matching the `⊥` maximum of
    `Problem.lean`.
  - `r_Sum`: `a` has fewer `1`s than `b` (cardinalities of sets of columns).
  - `r_Lex`: some column has `0` in `a` and `1` in `b`, and `a` and `b` agree on all columns to
    its left (by `colLt`).
- `Precedes r u a b`: strictly before, or tied with `rowLt a b` (tie-breaking by row index).
- `IsTarget t`: `t` is the last row of `upto` (the selected row `i`).
- `InTop r k u`: fewer than `k` rows precede the selected row in `r(M ∘ u)`, that is
  `π(i) ≤ k`.
- `count A r k = #{u | InTop r k u} + (if InTop r k (1,…,1) then 0 else 2^m)`.
  - This equals `∑_u (1 + 1_{π_u(i) ≤ k} − 1_{π₀(i) ≤ k})`, with `π₀ = r(M) = r(M ∘ (1,…,1))`.
  - The cardinalities are `Nat.card`s, so `count` is noncomputable. This is allowed for the
    problem, which is not a coding.

Isomorphism invariance (`count_iso`) is proved by transporting each definition along the
isomorphism. On structures that are not well-formed the count is still defined, but it never
matters: the claim is about `(problem q).restrict (wfSentence q)`, which is `0` there, and the
decoder returns `none` there.

## Faithfulness and decoding

- `Matches x A σ τ` says that a structure `A` represents a well-formed instance `x`, through
  numberings `σ : Fin n ≃ rows` and `τ : Fin m ≃ columns` that follow `rowLt` and `colLt`, carry
  the entries, and send `upto` to the first `i` rows.
- `Matches.count_eq` proves that such a structure has `count A = Problem.count q x`. The proof
  compares the three ranking functions on `{0,1}` rows with `List.maximum`, `List.sum` and
  `List.Lex` of `Problem.lean` (`strictlyBefore_vec`).
- `faithful`: the encoding of a well-formed instance is well-formed and matches it. An ill-formed
  instance gives a structure that is not well-formed (because of the junk elements), so both
  sides are `0`.
- `decoding`: the decoder `decode S` first decides `WF` on the presented structure (a decidable
  check over `Fin S.card`) and returns `none` when it fails. Otherwise it reads off:
  - `n` = number of rows and `m` = number of columns;
  - the entry at indices `(j, c)`, from the row with `j` rows before it and the column with `c`
    columns before it;
  - `i` = the size of `upto`.

  `sound` holds because the presented structure matches the decoded instance; `total` holds
  because `WF` is what the decoder checks.

Checked by running the encoder and the decoder outside the file. The decoder applied to a
presentation of the encoding of `[[1,0,1],[0,0,1],[1,1,0]]` with `i = 2` gives the instance
back, also with the universe listed in another order. It returns `none` on the encoding of an
instance with rows of different lengths.

## The claim

`MainStatement` is the dictated statement: for every fixed part `q` (ranking function and
`k ≥ 1`), the problem restricted to well-formed structures is `#P`-hard under the library's
one-call reductions (`SharpP.OneCallHard`). The paper states `FP^#P`-hardness; the statement
form is the one given in the task and is not adjusted here.
