# Notes on `Spec.lean`

`Spec.lean` states Corollary 6 of the paper ("MCS Counting is #P-complete, even
on binary strings") for the counting problem `Problem.count` of `Problem.lean`,
with the DescriptiveComplexity library:

    def MainStatement : Prop :=
      DescriptiveComplexity.SharpP.OneCallComplete (Spec.problem.restrict Spec.wfSentence)

`MainStatement` is neither proved nor assumed. Everything else (`encoding_size`,
`faithful`, `decoding`) is proved without `sorry` and with only the standard
axioms. `scripts/check.sh` prints `CHECK PASSED`.

## The vocabulary `Spec.L`

The vocabulary is declared with the library's `fo_language` command, with the
prefix `mcs`:

| symbol  | arity | meaning                                         |
| ------- | ----- | ----------------------------------------------- |
| `le`    | 2     | `le x y`: position `x` comes no later than `y`  |
| `delim` | 1     | position `x` carries the delimiter `#`          |
| `one`   | 1     | position `x` carries the letter `1`             |

It is the standard vocabulary of words over the three-letter alphabet
`{0, 1, #}`: one unary predicate per letter, except `0`, which is the default
(a position of a string that is not marked `one` carries `0`).

## The encoding (`Spec.encoding`)

An instance `S = [S₁, …, S_k]` is encoded as the word

    # S₁ # S₂ ⋯ # S_k

over `{0, 1, #}`, with one delimiter before each string. This is the
"one delimiter per string" encoding that `Problem.size` describes
(Problem.NOTES.md, item 6).

- **Universe.** `Spec.Cell S = Σ j : Fin S.length, Fin (|S_j| + 1)`. The cell
  `⟨j, 0⟩` is the delimiter that opens `S_j`, and the cell `⟨j, k + 1⟩` is the
  position of letter number `k` of `S_j`. The universe has exactly
  `Σⱼ (|S_j| + 1) = Problem.size S` elements (`Spec.card_cell`). So both size
  bounds of `Encoding` hold with constant 1 and exponent 1. The declared size is
  `Problem.size` itself, so `encoding_size` holds by `rfl`.
- **Relations** (`Spec.cellRel`, computable and `Bool`-valued):
  - `le` is the lexicographic order on `(j, k)`. It is the order of the
    positions in the word: strings in their order in the list `S`, the
    delimiter of a string before its letters, and the letters in order.
  - `delim` holds exactly on the cells `⟨j, 0⟩`.
  - `one` holds on `⟨j, k + 1⟩` exactly when letter `k` of `S_j` is `true`, and
    never on a delimiter.
- **No numbers.** An instance contains no numbers, so the instruction about
  unary encodings and capping numbers does not apply. Every symbol of the input
  is one element of the universe.
- **Binary alphabet.** `Bool` is the alphabet, as in `Problem.lean`: `true` is
  the letter `1` (marked by `one`), and `false` is the letter `0` (unmarked).

The empty instance `[]` is encoded as the empty structure. The library allows
this: the size bounds hold, and the count of the empty structure is `0`, which
is `Problem.count []`.

## The problem on structures (`Spec.problem`)

The count is defined from the relations alone, with no decoding step, so
isomorphism invariance can be proved directly (section `Iso`):

- `InBlock s p`: the position `p` belongs to the string opened by the
  delimiter `s`. That is, `s` is a delimiter, `s < p`, and no delimiter `q`
  satisfies `s < q ≤ p`. Positions before the first delimiter belong to no
  string, and the letter of a delimiter is never read. Neither case occurs in a
  well-formed structure.
- `SubseqOf X s`: the binary string `X` has an *arrangement* in the string
  opened by `s`. An arrangement is a strictly increasing list of positions of
  that string whose letters, in order, are those of `X`. This is the paper's
  definition of a subsequence through positions `δ₁ < ⋯ < δ_|X|`
  (Problem.NOTES.md, `IsSubseq`). It is stated with a list rather than with a
  sorted enumeration of the positions, so that it makes sense on every
  structure, finite or not.
- `IsCommon A X`: `X` is a subsequence of the string opened by every
  delimiter. `IsMCSOf A X`: `X` is a common subsequence, and every common
  subsequence `Y` with `X` a subsequence of `Y` (`Problem.IsSubseq`) equals `X`.
  These follow `Problem.IsCommonSubseq` and `Problem.IsMCS` word for word.
- `problem A = Set.ncard {X | IsMCSOf A X}`, the number of MCSs, as in
  `Problem.count_eq_ncard`. The value is `0` when the set is infinite, which
  happens for instance when there is no delimiter. This matches
  `Problem.count []`.

The strings of a structure are read as a *set* (one per delimiter). The order
of the strings and repeated strings do not matter, just as in the paper and in
Problem.NOTES.md, item 2.

## Well-formedness (`Spec.wfSentence`, `Spec.wellFormed`)

`wfSentence` is a first-order sentence, written with the library's `fo%`
syntax. It states:

1. `le` is a linear order: reflexive, transitive, antisymmetric, total.
2. Every position that is not a delimiter has a delimiter before it, i.e. the
   word starts with `#` (or is empty).
3. No delimiter carries the letter `1`.

`Spec.realize_wfSentence` proves that a structure satisfies it exactly when it
satisfies the Lean predicate `Spec.IsWF`.

With these three conditions, the finite well-formed structures are exactly the
words of the form `# w₁ # w₂ ⋯ # w_k` with `wᵢ ∈ {0,1}*`, which are the words
the encoder produces. Only condition 1 is needed for the decoder to be correct.
Conditions 2 and 3 exclude junk: letters that belong to no string, and a
letter `1` written on a delimiter. With them, the well-formed structures are
the encodings of instances rather than a superset. That every finite
well-formed structure is isomorphic to the encoding of its decoded instance is
an informal observation; it is not proved in Lean and is not needed by any of
the required declarations.

`wellFormed` is `DecisionProblem.ofSentence wfSentence`, as required.
`problem.restrict wfSentence` is `problem` on well-formed structures and `0` on
the others.

## Faithfulness (`Spec.faithful`)

`faithful : encoding.CountFaithful Problem.count (problem.restrict wfSentence)`
is proved in two steps:

- Encoded words are well-formed (`Spec.enc_wf`), so the restriction does not
  change the count.
- In the encoded word, the delimiters are the cells `⟨j, 0⟩`. The positions of
  the string opened by `⟨j, 0⟩` are the cells `⟨j, k + 1⟩`, in increasing order
  (`Spec.encPositions`), and their letters spell `S_j`. So the common
  subsequences of the structure are those of `S` (`Spec.enc_isCommon`), and the
  counts are equal (`Spec.count_eq`, through `Problem.count_eq_ncard`).

## The decoder (`Spec.decoding`)

`Spec.decode : FinPresentation Spec.L → Option Problem.Instance` is a plain
computable definition. It works as follows:

- It checks that the presented order is linear (`Spec.linB`) and returns
  `none` otherwise.
- It lists the delimiters, sorted by the presented order (`List.mergeSort`
  with the presented `le`).
- For each delimiter `s`, it lists the positions of the string opened by `s`
  (`Spec.inBlockB`, a decidable rendering of `InBlock`), sorts them by the
  presented order, and reads their letters.

`sound`: when the order is linear, the sorted lists are strictly increasing and
list exactly the positions of each string. The common subsequences of the
presented structure are therefore those of the decoded instance
(`Spec.decode_isCommon`), and the counts are equal. This is stated against the
unrestricted `problem`, as `CountDecoding L wellFormed Problem.count problem`
requires.

`total`: a well-formed presentation has a linear order, so `decode` returns
`some`.

The decoder accepts every presentation with a linear order, a superset of the
well-formed ones. On presentations that fail conditions 2 or 3, it drops the
letters that come before the first delimiter and ignores letters written on
delimiters. This is exactly how `problem` reads such structures, so the decoded
instance still has the count of `problem`. Since the strings are read in the
presented order, decoding an encoded word gives back the original instance.
This was checked with `#eval` on a few examples, including presentations whose
universe is permuted (not part of the build).

The encoder and the decoder are both compiled by `scripts/CheckSpec.lean`.
`Spec.problem`, `Spec.wfSentence` and `Spec.wellFormed` are `noncomputable`,
because they use `Set.ncard` and the library's formula builders. This is allowed
for the problem and the sentence.

## Other choices

- **Global order.** The order `le` covers the whole word, including the
  delimiters and the order between strings. This is the usual presentation of a
  string as a finite structure, and it is how a string encoding of the instance
  looks. A per-string order would carry less information. With the global
  order, wf condition 1 is the plain statement that `le` is a linear order.
- **The empty string** `[]` in an instance is a delimiter immediately followed
  by another delimiter, or by the end of the word. Its only subsequence is the
  empty string, consistent with Problem.NOTES.md, item 5.
- **Reduction notion.** `MainStatement` uses the library's one-call
  completeness for `#P` (`SharpP.OneCallComplete`), exactly as the task
  prescribes, for the restricted problem `problem.restrict wfSentence`.
