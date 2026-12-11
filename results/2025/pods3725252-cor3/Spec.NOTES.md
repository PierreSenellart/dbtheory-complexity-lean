# Notes on Spec.lean

`Spec.lean` states Corollary 3 of Buzzega, Conte, Kobayashi, Kurita, Punzi (PODS 2025): *MCS
Assessment is NP-hard, even if z = O(n)*. The concrete problem is `Problem.IsYes` from
`Problem.lean`, which already contains the restriction `z ≤ n`. The statement is

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

It is neither proved nor assumed. Everything else is proved: the size bounds, `encoding_size`,
`faithful` and `decoding`. `scripts/check.sh` passes, with only the standard axioms.

## Vocabulary `Spec.L`

`L` is relational. Its symbols are declared by hand as the inductive `Spec.Rel`; `rStr`, `rPos`, …
are the same symbols typed at `L.Relations n`.

| symbol | arity | meaning |
|---|---|---|
| `str t` | 1 | `t` is an input string |
| `pos t p` | 2 | `p` is a position of the string `t` |
| `lt p q` | 2 | position `p` comes strictly before position `q` |
| `lab p s` | 2 | position `p` carries the symbol `s` |
| `sym s` | 1 | `s` is a symbol of the alphabet |
| `bpos j` | 1 | `j` is a bit position |
| `bit s j` | 2 | the binary digit of place `j` of symbol `s` is 1 |
| `bitLt j j'` | 2 | bit position `j` has a smaller place value than `j'` |
| `thr c` | 1 | `c` is in the marked set carrying the threshold |

## The problem on structures (`Spec.problem`, `Spec.Holds`)

On a structure `A`:

* **Subsequence.** `Embeds t X`, for a list `X : List A`, holds when there are positions
  `f 0, …, f (m-1)` of `t`, strictly increasing for `lt`, with `f i` carrying the label `X[i]`.
  This is the paper's definition of a subsequence (increasing indices `δ₁ < … < δ_|X|`), read on
  the structure.
* **Common subsequence and MCS.** `IsCommon X`: `Embeds t X` for every string `t`. `IsMCS X`:
  `X` is common, and every common `Y` with `X` as a sublist equals `X`. This mirrors
  `Problem.IsMCS`. Candidate subsequences are lists of arbitrary elements, not only symbols.
  - When there is at least one string, only labels can occur in a common subsequence.
  - When there is no string, every list is common and (in a nonempty universe) no MCS exists.
    This matches the concrete side, where `S = ∅` has no MCS.
* **Threshold.** `thrCard A`, the cardinality of the `thr` set, stands for `k = z + 1`.
  `Holds A` is
  `(k ≤ 1 ∨ ∃ t, str t ∧ k ≤ |t| + 1) ∧ ∃ F : Finset (List A), k ≤ |F| ∧ ∀ X ∈ F, IsMCS X`.
  - The first conjunct is `z ≤ n`, with `n` the maximum number of positions of a string (`0`
    if there is none).
  - The second is "more than `z` MCSs", i.e. at least `z + 1 = k` pairwise distinct ones.
  - Writing `z + 1` rather than `z` lets a natural-number cardinality represent every relevant
    integer threshold, `z = -1` included.
* **Isomorphism invariance** (`holds_map`) transports lists, finsets of lists and marked sets
  along the isomorphism.

## The encoding (`Spec.encoding`)

The declared size is `Problem.size`, so `encoding_size` is `rfl`.

The universe of an instance `I = (S, z)` is the inductive `Spec.Elem I`, finite through
`Elem.equivSum`. It has:

* one element `str t` per string `t ∈ S`, indexed by the subtype `{X // X ∈ S}`;
* one element `pos t i` per position `i < |t|` of each string;
* one element `sym a` per symbol `a` of the alphabet, i.e. the symbols occurring in `S`;
* `size I + 1` bit positions `bpos j`;
* `capThr I` threshold elements `thr c`, where `capThr I = min (z + 1).toNat (n + 2)`.

The relations (`Spec.relBool`, which is computable):

* `pos (str t) (pos t i)` holds.
* `lt (pos t i) (pos t i')` holds iff `i < i'`; `lt` never relates positions of different
  strings.
* `lab (pos t i) (sym a)` holds iff `t[i] = a`.
* `bit (sym a) (bpos j)` holds iff `a.testBit j`.
* `bitLt (bpos j) (bpos j')` holds iff `j < j'`.
* The unary symbols mark their own sort; `thr` marks all `thr` elements.

### Choices in the encoding

1. **Symbols as elements, carrying their binary names.** Symbols are arbitrary natural numbers,
   counted in binary by `Problem.size`.
   - A unary encoding of a symbol (a marked set of size `a`) would break `card_le`: one string
     `[2^m]` has size `Θ(m)`.
   - Capping a symbol would change the answer, since it can merge distinct symbols.

   So each distinct symbol is one element, and its value is written in binary on the bit
   positions (`bit`, with place values given by `bitLt`). The problem only uses the identity of
   symbol elements; the MCSs of `S` depend only on which positions carry equal symbols. The
   binary names make the structure carry the actual symbol values. Well-formedness requires
   distinct symbols to have distinct names, so a well-formed structure is consistent with an
   instance in which distinct symbol elements are distinct numbers.
2. **`size I + 1` bit positions.** `le_card` needs the universe to be polynomially large in
   `Problem.size`. The size counts the bits of every symbol occurrence and the bits of `|z|`,
   while the structure has one element per position and per distinct symbol, and only a capped
   threshold. For example, `S = ∅` with a huge `z` has a huge size, and without bit positions
   its universe would have at most 2 elements.
   - Taking `size I + 1` bit positions gives `size ≤ |universe|` directly. It is enough for
     every symbol, since each symbol `a` of the alphabet is `< 2 ^ size`.
   - It stays linear: `|universe| ≤ 6 (size + 1)`. The library's own binary encoding
     (`binarySubsetSumEncoding`) makes the same choice.
3. **Threshold capped, then written in unary.** `z` is an integer in binary, so a unary `z`
   would break `card_le`. The encoder writes `capThr I = min (z+1).toNat (n+2)` in unary as the
   `thr` set. The cap does not change the answer:
   - if `z < 0`, `capThr = 0`: both sides are yes-instances (`z ≤ n`, and `F = ∅` has more
     than `z` elements);
   - if `0 ≤ z ≤ n`, `capThr = z + 1` exactly;
   - if `z > n`, `capThr = n + 2`: both sides are no-instances, because the bound `z ≤ n`,
     i.e. `k ≤ n + 1`, fails.

   The cap `n + 2 ≤ size + 2` is polynomial (linear) in the size (`isYes_iff_capThr`). The
   shift by one (`k = z + 1`) avoids a separate sign: the clamp lower bound `0` stands for
   every negative `z`.
4. **Strings as a `Finset`.** Distinct elements of `S` are distinct string elements; the
   encoder enumerates them through the subtype `{X // X ∈ S}`, which is computably finite.

## Well-formedness (`Spec.wfSentence`, `Spec.WF`)

`wfSentence` is a first-order sentence, the conjunction of nine conditions.
`realize_wfSentence` proves it equivalent to the Lean proposition `Spec.WF`:

1. `lt` is irreflexive on the positions of each string;
2. `lt` is transitive on the positions of each string;
3. `lt` is total on the positions of each string;
4. each position of a string carries exactly one label;
5. every label is a symbol;
6. `bitLt` is irreflexive on bit positions;
7. `bitLt` is transitive on bit positions;
8. `bitLt` is total on bit positions;
9. two distinct symbols differ at some bit position.

Conditions 1–4 let each string element denote a word. Conditions 5–9 hold of every encoded
structure and make the binary names a genuine binary naming of the symbols. Every encoded
structure satisfies all nine (`wf_elem`).

Some junk is not excluded, because the semantics handles it:

* elements of no sort, or of several;
* positions shared by several strings;
* `lt` or `lab` facts on non-positions;
* `thr` marking arbitrary elements;
* two string elements with the same word.

On such structures `Holds` still has a definite meaning, and the decoder reads them back without
changing the answer (see below). Exact characterization of the image of the encoding up to
isomorphism is not first-order anyway: the number of bit positions is `size + 1`, and the
threshold is the count of `thr` elements.

## Faithfulness (`Spec.faithful`)

For every instance `I`, `Problem.IsYes I ↔ WF (Elem I) ∧ Holds (Elem I)`. This follows from
three facts:

* each string element is presented by the word of its symbol elements (`presents_encWord`);
* reading symbol elements back as numbers maps these words onto `S`, injectively on the letters
  that occur;
* the capped threshold gives the same answer.

## Decoding (`Spec.decoding`)

`Spec.decode : FinPresentation L → Option Problem.Instance` is computable. It returns `none`
unless the presentation is nonempty and satisfies `WF`; `WF` is decided by a `Decidable` instance
over `Fin card`. Otherwise it returns:

* **Strings:** for every string element `t`, the positions of `t` sorted along `lt`
  (`List.mergeSort` on the positions, which `WF` makes a strict linear order). Each position is
  mapped to its unique label, and the label is read as its index in `Fin card`. The result is a
  `Finset`, so string elements with the same word give one string; this changes neither the
  common subsequences nor `n`.
* **Threshold:** `z = k - 1`, with `k` the number of `thr` elements.

Symbols are decoded as element indices, not as the binary values of their names. The answer only
depends on which positions carry the same symbol element, and the index map is injective.
`decode_sound` proves `IsYes (decode S) ↔ Holds (Fin S.card)`; `decode_total` proves that every
nonempty well-formed presentation decodes.
