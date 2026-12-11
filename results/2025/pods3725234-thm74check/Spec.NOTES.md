# Notes on `Spec.lean`

`Spec.lean` restates `k-Check Sufficient Reason({0,1}, D_H)` (`Problem.lean`)
as a decision problem on finite structures, one problem for each fixed odd
`k ≥ 3` (`q : Problem.Param`). It also gives a size-honest encoding of the
concrete instances, a first-order well-formedness sentence and a computable
decoder. `MainStatement` says that the problem restricted to well-formed
structures is coNP-hard for every `q`. It is stated, not proved.

## Vocabulary (`Spec.L q`)

All values of `q` share one vocabulary, `Language.sufficientReason`
(prefix `sr`), declared with the library's `fo_language`. `Spec.L q` is an
`abbrev` for it, and its `IsRelational` instance is the generated one.

| symbol | arity | meaning |
|---|---|---|
| `isPos v` | 1 | the vector `v` belongs to `S⁺` |
| `isNeg v` | 1 | the vector `v` belongs to `S⁻` |
| `comp c` | 1 | the position `c` is one of the components `1, …, n` |
| `xOne c` | 1 | `x̄` has bit 1 at position `c` |
| `inX c` | 1 | the position `c` belongs to `X` |
| `one v c` | 2 | the vector `v` has bit 1 at position `c` |
| `defd v c` | 2 | position `c` is a coordinate of `v` (it records the vector's length) |

A *vector* is an element marked `isPos` or `isNeg`. A *component* is an
element marked `comp`. An element marked both `isPos` and `isNeg` is a point
of `S⁺ ∩ S⁻`; Problem.lean allows this overlap, so the encoding does too.

## The problem on structures (`Spec.problem q`)

On a structure `A`, `problem q` is `CheckOn q.1 …`. It holds when:

* `A` is finite;
* there are at least `k` vectors (the paper's assumption `|S⁺ ∪ S⁻| ≥ k`,
  which Problem.lean puts in `WellFormed`, is part of the problem here and
  not of the well-formedness sentence);
* `SufficientOn` holds: for every point `z : A → Prop` that agrees with
  `xOne` on the components marked `inX`, the classifier gives the same
  output at `z` as at `xOne`.

Here:

* a *point* is any predicate on `A`, read only on the components (so every
  `ȳ ∈ {0,1}ⁿ` is a point, and two points that agree on the components are
  interchangeable);
* `hdist z v` is the Hamming distance: the number of components where `z`
  and `one v ·` differ;
* `KnnPosOn` is `f^k_{S⁺,S⁻}(z) = 1`, written exactly as in `Problem.knnPos`.
  There must be a set `T` of exactly `k` vectors with
  `k < 2·|{t ∈ T | isPos t}|`, and every vector in `T` is at most as far
  from `z` as every vector outside `T`.

`hdist`, `KnnPosOn`, `SufficientOn`, `CheckOn` and `WFOn` take plain
predicates instead of a structure. Isomorphism invariance
(`checkOn_equiv_iff`) is then a transport along an equivalence that maps
each predicate to the other.

## Well-formedness (`Spec.wfSentence q`, `Spec.wellFormed q`)

The sentence is the same for every `q`. Its realization is `WFOn`
(`realize_wfSentence`). It is the conjunction of:

1. some component exists (`n > 0`);
2. every position marked `inX` is a component (`X ⊆ {1, …, n}`);
3. for every vector `v` and every element `c`, `defd v c ↔ comp c` (every
   vector of `S⁺ ∪ S⁻` lies in `{0,1}ⁿ`);
4. two vectors with the same bits on every component are equal (`S⁺ ∪ S⁻`
   is a *set* of vectors; without this, two copies of a point would count
   twice in `T`).

The sentence allows these, and the decoder handles them:

* elements with no role (neither component nor vector). The encoding always
  has some: position `0`, for example. The semantics ignores them;
* an element that is both a component and a vector;
* `one`, `xOne` and `defd` facts at non-components. The semantics and the
  decoder ignore them; only `defd` takes part in condition 3.

## The encoding (`Spec.encoding q`)

`size` is `Problem.size` (`encoding_size` holds by `rfl`).

**Universe.** `Univ I = Fin (bound I + 1) ⊕ {u // u ∈ S⁺ ∪ S⁻}`:

* *positions* `0, 1, …, bound I`;
* one element per vector of `S⁺ ∪ S⁻` (a vector in both sets is one element
  marked both `isPos` and `isNeg`).

`bound I` is the maximum of:

* `|x̄|`;
* the lengths of the vectors of `S⁺ ∪ S⁻`;
* the capped indices `min i (size I)` for `i ∈ X`.

**Relations** (`encRel`, made of `encIsPos`, …, `encDefd`; all `Bool`-valued
and computable):

* `comp p` iff `1 ≤ p ≤ |x̄|`. Component `p` is list index `p - 1`, matching
  the paper's numbering from 1, as in Problem.lean;
* `xOne p` iff `p ≥ 1` and `x̄[p-1] = 1`;
* `one u p` iff `p ≥ 1` and `u[p-1] = 1`;
* `defd u p` iff `1 ≤ p ≤ |u|`. The vector's length is a set of positions,
  i.e. it is written in unary;
* `inX p` iff `p = min i (size I)` for some `i ∈ X`;
* `isPos u` / `isNeg u` iff `u ∈ S⁺` / `u ∈ S⁻`.

**Numbers.**

* The dimension `n` is written in unary: it is the number of positions
  marked `comp`.
* Each vector's length is written in unary through `defd`.
* Each index `i ∈ X` is written in unary as a position. Before that it is
  capped to `min i (size I)`. The cap is needed: `Problem.size` counts only
  `Nat.size i + 1` for an index, so an uncapped index would make the
  universe exponential in the size (`card_le` would fail). Capping does not
  change the answer:
  * an index `i ≤ |x̄|` is unchanged, because `|x̄| < size I`;
  * an index `i > |x̄|` (ill formed) stays outside the components, because
    `min i (size I) > |x̄|`.

  The cap is `size I` and not something smaller like `|x̄| + 1` because of
  `le_card`. One out-of-range index adds `Nat.size i + 1` to `Problem.size`,
  so the universe must grow with `Nat.size i`. Since
  `Nat.size i ≤ min i (size I) ≤ bound I`, the bound does.

**Ill-formed inputs** are represented faithfully, without any flag computed
by the encoder:

* `|x̄| = 0`: there is no component (condition 1 fails);
* a vector of the wrong length: some position in `1, …, bound I` is a
  coordinate of it but not a component, or the other way round (condition 3
  fails);
* an index `0` or `> |x̄|` in `X`: a non-component position is marked `inX`
  (condition 2 fails);
* `|S⁺ ∪ S⁻| < k`: `problem q` fails.

**Size bounds.** `Nat.card (Univ I) = bound I + 1 + |S⁺ ∪ S⁻|`.

* `card_le`: the cardinality is at most `2·(size I + 1)`, since
  `bound I ≤ size I` and `|S⁺ ∪ S⁻| ≤ size I`.
* `le_card`: `size I ≤ 4·(card + 1)²`. Each vector, `x̄` and each index adds
  at most `bound I + 1` to the size, and `|X| ≤ bound I + 1`.

## Faithfulness (`Spec.faithful q`)

`faithful` and `decoding` both rest on one lemma, `Corresp.checkOn_iff`. It
applies to a structure and an instance linked by a correspondence
`Corresp`:

* an injective enumeration `ec` of the components by `Fin n`;
* a map `ev` from vectors to bit lists that is injective on vectors and
  hits `S⁺ ∪ S⁻` exactly;
* `ec` and `ev` match the bits, `x̄`, `X`, `S⁺` and `S⁻`.

Under these conditions `CheckOn` is equivalent to `Problem.IsYes`. Inside
the proof:

* the abstract and concrete distances agree (`Corresp.hdist_eq`, via
  `hamming_eq_card`);
* the two classifiers agree (`Corresp.knnPos_iff`, by a bijection between
  sets of vector elements and subsets of `S⁺ ∪ S⁻`);
* points and lists `ȳ` are converted both ways (`Corresp.sufficient_iff`).

For an encoded instance:

* if it is well formed, `enc_corresp` gives the correspondence, and
  `enc_wf` shows the sentence holds;
* if the encoded structure satisfies the sentence and `problem q`, then the
  instance is well formed (`enc_wellFormed_of`).

## Decoding (`Spec.decoding q`)

`decode S` returns `none` unless `wfCheck S` holds. `wfCheck` is the
sentence's conditions, decided on the tables. Otherwise `decode` returns
`decodeInst S`, built as follows:

* the components are the elements marked `comp`, in increasing order of
  `Fin S.card` (`Finset.orderEmbOfFin`); `n` is their number;
* `x̄` and each vector are read as lists of bits on the components in that
  order;
* `S⁺` / `S⁻` are the lists of the elements marked `isPos` / `isNeg`;
* `X` is the set of indices `j + 1` of the components marked `inX`.

Condition 4 of the sentence makes the reading of vectors injective, so no
two vector elements collapse to one list. `decode_sound` uses
`dec_corresp`, and `decode_total` uses `realize_wfSentence`. Any order on
the components works: the problem is invariant under permuting components.

On a small instance, decoding a hand-written presentation returns exactly
the expected instance. That was checked with `#eval` in a scratch file and
is not part of the project.
