# Notes on Spec.lean

`Spec.lean` states Corollary 4.7(2), second sentence, of "Query Repairs" (ten Cate, Kolaitis,
Lutz): for every bound `b` on the number of input examples, ⪯^cod-generalization-verification
restricted to at most `b` examples (`Problem.IsYes b`) is in DP, and for some bound `b` it is
DP-hard. `MainStatement` uses the library's `Cslib.Complexity.DP` (intersections of an NP and a
coNP language) and `Cslib.Complexity.DPHard` (every DP language, under any injective encoding,
reduces to it by a polynomial-time many-one reduction), both relative to the encoding
`Spec.enc`. `MainStatement` is stated, not proved.

## The encoding `Spec.enc`

Everything is built from the library's encodings in `Turing.MultiTapeTM`:

* `encNat`: a natural number as its binary digits, least significant first (`Nat.bits`);
  `0` is the empty word. Its length is `Nat.size n`.
* `frame w`: each bit `b` of `w` written as `true, b`, followed by `false`; length `2|w| + 1`.
* `encList e`: the concatenation of the framed codes of the elements.
* `encPair e₁ e₂`: framed code of the first component followed by the code of the second.

On top of these, `Spec.lean` defines:

| Object | Encoding |
|---|---|
| fact / atom `(name, args)` (`encFact`) | `encPair encNat (encList encNat)` |
| finite set `s` under element encoding `e` (`encFinset e`) | `encList encBits` of the list of codes `e a`, `a ∈ s`, sorted in increasing lexicographic order of `List Bool` (Mathlib's `LinearOrder (List Bool)`, `false < true`) |
| database instance (`encDB`) | `encFinset encFact` |
| data example `(I, a)` (`encExample`) | `encPair encDB (encList encNat)` |
| CQ (`encCQ`) | `encPair (encList encNat) (encList encFact)` of `(head, body)` |
| examples `E` (`encExamples`) | `encPair (encFinset encExample) (encFinset encExample)` of `(E⁺, E⁻)` |
| input `(q, E, q')` (`enc`) | `encPair encCQ (encPair encExamples encCQ)` of `(q, E, q')` |

Choices:

1. **Reuse of library encodings.** Numbers are binary (`encNat`, not `encUnary`), matching the
   binary lengths counted by `Problem.size`. Lists and pairs use the library's framed `encList`
   and `encPair`, as recommended by the library manual.
2. **Finite sets** (`Finset`) have no canonical order of their own in Lean, so a set is encoded
   by the sorted list of its elements' codes, ordered lexicographically as bit strings. This is
   a canonical, computable representation (`Finset.sort` by merge sort). It is injective because
   the set of codes determines the set (`Finset.sort_toFinset`, injectivity of the element
   encoding). The elements are distinct, so each element of the set appears once.
3. **CQ bodies** are lists in `Problem.lean`, so they are encoded as lists, in their given order
   and with their repetitions; the same holds for heads and tuples.
4. **Structures to tuples.** `CQ`, `Examples` and `Instance` are mapped to the tuples of their
   fields in declaration order (`(head, body)`, `(pos, neg)`, `(q, E, q')`), right-nested, and
   then encoded with `encPair`. The injectivity of these field maps is proved inline.
5. **The parameter `b` is not encoded.** It is the fixed part of the problem (`Problem.Param`),
   not part of `Problem.Instance`; one language `{i | Problem.IsYes b i}` is considered for each
   `b`, all under the same encoding `Spec.enc`.
6. **Ill-formed inputs** (in the sense of `Problem.WellFormed`) are instances like any other
   and are encoded the same way; they are no-instances by the definition of `Problem.IsYes`.
7. **Computability.** `enc` is a computable definition (it compiles, and `#eval` evaluates it);
   it is built from computable embeddings with `Function.Embedding.trans`.

## Size bounds

`Spec.enc_length_le` and `Spec.size_le_enc` show that `(enc i).length` and `Problem.size i` are
linearly related (`d = 1`):

* `(enc i).length ≤ 100 * (Problem.size i + 1)`;
* `Problem.size i ≤ 2 * ((enc i).length + 1)`.

They follow from per-level bounds proved in `Spec.lean`: for numbers, `Nat.size n ≤ bits n ≤
Nat.size n + 1`; for lists of numbers, `|encList encNat l| ≤ 2·listSize l` and `listSize l ≤
2·|encList encNat l|`; then facts, databases, data examples, sets of examples, CQs and full
inputs, each level losing at most a constant factor from framing (`length_encFinset` gives the
exact length of a set encoding).

## Statement

`MainStatement` is exactly the definition required by the task. Its docstring is placed after
`open Cslib.Complexity in`, directly before `def`, since a docstring cannot precede `open … in`.
