# Notes on Spec.lean (Theorem 7.9, decision version on finite structures)

`Spec.lean` states Theorem 7.9 on finite structures, for the decision problem
`Problem.IsYes q` of `Problem.lean`. `q = (c₁, c₂)` is the fixed part. Each instance is a
database over `S₁/2`, `S₂/2`, `T/3` together with an integer bound `k`. The question is whether
the numeric column of `T` lies in `ℕ ∪ {−1}` and GLB-CQA(g()) is a number `≤ k`.

## Vocabulary `Spec.L q`

The same vocabulary (`Spec.Lang`) is used for every `q`. The parameter enters only through the
well-formedness sentence and the problem.

| symbol | arity | meaning |
|---|---|---|
| `s1 a b` | 2 | the fact `S₁(a, b)` |
| `s2 a b` | 2 | the fact `S₂(a, b)` |
| `tkey e a b` | 3 | the element `e` is a `T`-fact with key `(a, b)` |
| `tneg e` | 1 | the value of the `T`-fact `e` is negative |
| `tbit e p` | 2 | bit `p` of the magnitude code of the value of `e` is 1 |
| `kneg` | 0 | the bound is negative |
| `kbit p` | 1 | bit `p` of the magnitude code of the bound is 1 |
| `posn p` | 1 | `p` is a bit position |
| `le p p'` | 2 | the order on bit positions |
| `mark1 a` | 1 | `a` is the constant `c₁` |
| `mark2 a` | 1 | `a` is the constant `c₂` |

## The encoding (`Spec.encoding q`)

The universe of the encoding of `I` (`Spec.EU I`) is a disjoint sum of three parts:

* **one element per constant of the active domain** (`Spec.adom I.db`): every number that
  occurs in some position of an `S₁` or `S₂` fact, or in a key position of a `T`-fact;
* **one element per `T`-fact** (`{f // f ∈ I.db.t}`);
* **`Problem.size I` bit positions** (`Fin (Problem.size I)`), ordered by `le` as indices.

Relations:

* `s1`, `s2`, `tkey` hold between the corresponding elements.
* `mark1` holds of the constant element that equals `c₁` (if `c₁` is in the active domain), and
  `mark2` likewise for `c₂`. When `c₁ = c₂`, both marks are on the same element.
* **Integers are written as a sign and a magnitude code** (`Spec.intCode`). `n ≥ 0` is written
  as `(false, n)` and `−(n+1)` as `(true, n)`, which is Lean's `Int.ofNat` / `Int.negSucc`
  split. Every (sign, magnitude) pair therefore denotes exactly one integer, so there is no
  "−0" junk. The sign of a `T`-value is `tneg`. Its magnitude code is written in binary by
  `tbit e p ↔ testBit (code) (index p)`. The bound is written the same way with `kneg`/`kbit`.
* Numbers are read back with the library's `binNum`: the value is `∑ 2^rank(p)` over the marked
  positions, where `rank(p)` is the number of positions strictly below `p`.

The encoder (`Spec.encRel` with its helpers `s1B`, …, `mark2B`) is a plain computable `def`.
`#eval` on small instances behaves as expected.

### Why binary for the numbers, not unary or capped

The numbers of an instance are the `T`-values and the bound `k`. Both can be exponential in
`Problem.size` (their bit length), so a unary encoding would break `card_le`. Capping does not
work either, because it can change the answer. Take a database with one `S₁(a, c₁)`, one
`S₂(b, c₂)` and one `T(a, b, 2^m)`. It has a single repair, and its sum is `2^m`. With
`k = 2^m` the answer is yes; with `k = 2^m − 1` it is no. Any cap `B` that is polynomial in the
size (`Θ(m)`) sends both instances to `min(2^m, B) ≤ min(k, B)`, so both get the same answer.
Capping the values alone at some `B ≥ k + |T| + 1` would be harmless, but `k` can itself be
exponential. Hence both the values and the bound are written in binary.

### Size bounds

`(encoding q).size = Problem.size` holds by `rfl` (`Spec.encoding_size`).

* `le_card` (no compression): the universe contains `Problem.size I` bit positions. This is
  also what lets constants be abstract elements even though `Problem.size` counts their bit
  length.
* `card_le` (no padding): every fact contributes at least 1 to the size, so the active domain
  has at most `2(|S₁|+|S₂|+|T|)` elements. The universe therefore has at most
  `4 · Problem.size I` elements.
* Every magnitude fits on the positions: the magnitude code of `z` is `≤ |z| < 2^intBits z`,
  and `intBits z ≤ Problem.size I` for every `T`-value and for the bound.

### Constants as elements

Constants of `dom` are encoded as natural numbers in `Problem.lean`, but only equality between
them, and with `c₁`/`c₂`, matters (Problem.NOTES.md, item 5). So they are abstract elements
here, and the elements standing for `c₁` and `c₂` are marked. Constants that occur in no fact
do not appear. In particular, `c₁` and `c₂` have no element when they occur in no fact; nothing
depends on them in that case.

## The problem on structures (`Spec.problem q`)

`Spec.Rep q A φ I` says that the structure `A` **represents** the instance `I` under a naming
`φ : A → ℕ` of its elements. The conditions are:

* `φ` is injective on the *active* elements (`Spec.Active`: those occurring in a position of an
  `s1`/`s2` fact or in a key position of a `tkey` fact);
* an active element is named `q.c₁` (resp. `q.c₂`) exactly when it is marked `mark1`
  (resp. `mark2`);
* the `S₁`/`S₂` facts of `I` are exactly the named `s1`/`s2` pairs of `A`;
* the `T`-facts of `I` are exactly the triples `(φ a, φ b, val e)` with `tkey e a b`, where
  `val e` is the integer that `tneg e` and the `binNum` of `tbit e ·` denote (`Spec.factVal`);
* the bound of `I` is the integer that `kneg` and `kbit` denote (`Spec.boundVal`).

`problem q A` holds when `A` represents some yes-instance:
`∃ φ I, Rep q A φ I ∧ Problem.IsYes q I`. Some points about this definition:

* It reuses the semantics of `Problem.lean` verbatim: repairs, embeddings, `glbCQA`, `⊥`,
  `NumericOK`.
* All representations of a structure give the same answer (`Spec.Rep.isYes_iff`). Two
  representations differ by a renaming of constants that is injective on the constants and
  fixes `c₁`, `c₂`. `Problem.IsYes` is invariant under such a renaming (`Spec.isYes_renDB`).
* Facts use set semantics, as in `Problem.lean`. Two fact elements with the same key and the
  same decoded value denote a single `T`-fact. One fact element with several keys denotes
  several `T`-facts.
* Isomorphism invariance holds by transporting the naming along the isomorphism
  (`Spec.Rep.map`).
* On infinite structures the problem may be true or false; only finite structures matter.

## Well-formedness (`Spec.wfSentence q`)

The sentence is the first-order version of `Spec.WF q`:

* at most one element is marked `mark1`, and at most one is marked `mark2`;
* if `q.c₁ = q.c₂`, then `mark1` and `mark2` hold of the same elements; otherwise no element
  carries both marks.

This is exactly what is needed for a structure to represent an instance. The decoder names an
element `c₁` if it is marked `mark1`, `c₂` if it is marked `mark2`, and `c₁ + c₂ + 1 + index`
otherwise. This naming is injective, and it respects the marks, exactly under these
conditions.

**Nothing else is required.** Sorts need not be disjoint, `le` need not be a linear order, and
bits at non-positions are ignored. Every structure satisfying the sentence denotes a definite
instance through `binNum` and the relations, however odd its shape. For example, with a
non-linear `le`, `binNum` still gives each set of positions a well-defined value. The decoder
reads that value, so such a structure decodes soundly.

Encoded instances satisfy the sentence (`Spec.wf_enc`), since a mark is only ever on the
constant element equal to `c₁`/`c₂`.

## Faithfulness (`Spec.faithful`)

Every encoded instance satisfies `wfSentence q`. It also represents its own instance, with each
constant named by itself (`Spec.rep_enc`). By `Rep.isYes_iff`, `problem q` therefore holds of the
encoding of `I` exactly when `Problem.IsYes q I` holds.

## Decoding (`Spec.decoding q`)

`Spec.dec q S` works on a presented structure `S` and is a plain computable `def`:

1. It checks `Spec.wfB`, the Boolean form of `WF`, and returns `none` if the check fails.
2. Otherwise it returns `some ⟨dDB q S, dBound S⟩`:
   * elements are named by `Spec.dName`;
   * the `S₁`/`S₂` facts are the named `s1`/`s2` pairs;
   * the `T`-facts are the named keys of `tkey`, with values computed by `Spec.dMag`, a
     `Finset`-sum version of `binNum` (proved equal to it in `Spec.binNum_dMag`);
   * the bound is computed the same way.

Soundness: the decoded instance is represented by the presented structure (`Spec.rep_dec`), so
the two are equidecided by `Rep.isYes_iff`. Totality: `wfSentence` holds iff `wfB = true`
(`Spec.realize_wfSentence`, `Spec.wfB_iff`).

## The statement

`MainStatement` is the required statement: for every `q`, `wellFormed q ⊓ problem q` is NP-hard.
It is neither proved nor assumed.
