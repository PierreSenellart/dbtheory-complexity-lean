# Notes on `Spec.lean`: `RES_set(abcd|bef)` on finite structures

The statement: Proposition 7.8 of the conference paper (Proposition 7.12 of the
full version), second language: `RES_set(abcd|bef)` is NP-hard. In Lean:

    def MainStatement : Prop := DescriptiveComplexity.NP.Hard (Spec.wellFormed ⊓ Spec.problem)

`MainStatement` is stated, not proved. Everything else in `Spec.lean` is proved
in full (no `sorry`, only the standard axioms).

## Vocabulary `Spec.L`

A relational vocabulary with

| Symbol | Arity | Meaning |
|---|---|---|
| `edge x`, for each letter `x ∈ Σ = {a, b, c, d, e, f}` | 2 | `edge x u v`: the fact `u -x-> v` |
| `marked` | 1 | the marked set; its cardinality is the threshold `k` |

The relation symbols are the inductive `Spec.Rel`, with one constructor
`edge : Problem.Letter → Rel 2` indexed by the letters of `Problem.Letter` (the
alphabet of `Problem.lean`) and one constructor `marked : Rel 1`. There are no
function symbols. A set database `D ⊆ V × Σ × V` is exactly a family of six
binary relations on `V`, so set semantics (no duplicate facts) is built in.

A computable `Fintype Problem.Letter` instance is declared in `Spec.lean`; the
decoder enumerates the letters with it.

## The problem `Spec.problem`

On a structure `A`:

* the **facts** are the triples `(u, x, v) ∈ A × Σ × A` with `edge x u v`
  (`Spec.facts`);
* the **threshold** is the cardinality of the marked set (`Spec.budget`,
  `Set.ncard`);
* `Spec.WalkFrom F v w` is the walk relation of `Problem.WalkFrom`, for a set of
  facts `F` over an arbitrary node type; `Spec.HasLWalk F` is "some word of
  `Problem.L = {abcd, bef}` labels a walk in `F`", i.e. `Q_L` holds;
* `Spec.ResAtMost F k`: there is `C ⊆ F` with `|C| ≤ k` and no `L`-walk in
  `F \ C`. This is `RES_set(Q_L, F) ≤ k`, as in `Problem.IsYes`.

`problem A` holds iff `A` is finite and
`ResAtMost (facts A) |budget A|`. Finiteness is part of the property, as in
the library's other threshold problems (cardinalities are only meaningful on
finite structures). The language `L` is not re-typed: the definition uses
`Problem.L` itself.

Every element of the universe is a node. Elements with no incident fact are
isolated nodes; as noted in `Problem.NOTES.md`, they play no role. The marked
set is any set of elements: only its cardinality is read, and it may contain
nodes with incident facts.

## Well-formedness: `wfSentence = ⊤`

Every finite structure of the vocabulary represents an instance: its elements
are nodes, its relations give the facts, its marked set gives the threshold.
There are no junk structures, so the well-formedness sentence is `⊤` and
`wellFormed` holds of every structure. `wellFormed ⊓ problem` therefore has
the same yes-instances as `problem`.

## The encoding `Spec.encoding`

For an instance `I = (D, k)`:

* **Universe** `Spec.Univ I = {v : ℕ // v ∈ adom I} ⊕ Fin (Problem.size I)`:
  * the *active domain* `adom I`, the node identifiers occurring in the facts
    of `D` (as a subtype of a `Finset ℕ`, so it is a computable `Fintype` with
    decidable equality);
  * `Problem.size I` *filler* elements. These are isolated nodes.
* **Facts**: `edge x` holds of `(inl u, inl v)` iff `(u, x, v) ∈ D`, and never
  holds of a pair involving a filler element.
* **Threshold**: `marked` holds of the filler elements `inr j` with
  `j < min k |D|` (`Spec.cap I`), and of no active-domain node. This is the
  canonical initial segment `initSeg` of the library's unary representation
  (`DescriptiveComplexity.Numbers.Unary`), placed on the fillers.

The encoder `Spec.relBool` is a plain computable `def`. It decides membership
in `D` (a `Finset`) and compares indices.

### Why the threshold is capped at `|D|`

`k` is written in binary in `Problem.size` (`binLen k`). Writing it in unary
would need about `k` elements, which is exponential in `binLen k`, so the
`card_le` bound fails. The encoder writes `min k |D|` in unary instead. The
answer does not change: a contingency set is a subset of `D`, so its size is
at most `|D|`, and `RES_set(Q_L, D) ≤ k` iff `RES_set(Q_L, D) ≤ min k |D|`.
(`Spec.resAtMost_min` proves this; `Spec.faithful` uses it.) The capped value
is at most `|D| ≤ Problem.size I`, so it fits in the filler elements.

### Why there are filler elements

`Problem.size` counts the binary lengths of the node identifiers and of `k`.
For a fixed active-domain size, both can be arbitrarily large: one fact
`(2^1000, a, 0)` has size above 1000, and so does `(∅, 2^1000)`, whose capped
threshold is `0`. A universe made only of the active domain would break
`le_card` (the size must be polynomially bounded in the cardinality). The
universe therefore gets one isolated filler element per unit of
`Problem.size I`. This padding is linear, so both bounds hold with linear
constants:

* `card_le`: `|Univ I| = |adom I| + size I ≤ 2|D| + size I ≤ 3 · size I`, since
  `|adom I| ≤ 2|D|` and `|D| ≤ size I` (each fact contributes at least `1` to
  the size);
* `le_card`: `size I ≤ |Univ I|`.

`encoding.size` is `Problem.size` by definition, so `encoding_size` is `rfl`.

Filler elements are isolated nodes, so they do not change the database. Node
identifiers enter only through the active domain: the encoded structure
records which facts share which nodes, and the actual identifier values are
dropped, as is natural for an isomorphism-invariant problem.

### Faithfulness

`Spec.faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem)`. The
proof chains these equivalences:

`IsYes I` ↔ `ResAtMost ↑D k` (contingency `Finset`s versus `Set`s of facts)
↔ `ResAtMost ↑D (min k |D|)` (the cap)
↔ `ResAtMost (facts restricted to adom I) (min k |D|)` (along `Subtype.val`)
↔ `ResAtMost (facts (Univ I)) |budget (Univ I)|` (along `Sum.inl`; the marked
set has `min k |D|` elements).

Both transport steps use one lemma, `Spec.resAtMost_transfer`. It applies to
an injective map of nodes that carries the facts of one side exactly onto the
facts of the other, all facts of the target lying in its image. The same lemma
gives the isomorphism invariance of `problem`.

## The decoding `Spec.decoding`

For a presentation `S` with universe `Fin S.card`:

* the database is the set of facts `(i.val, x, j.val)` with
  `S.relBool (edge x) ![i, j]`. The `Fin` elements become the node
  identifiers `0, …, S.card - 1`.
* the threshold `k` is the number of marked elements.

The decoder always returns `some` (`Spec.decode`), matching `wfSentence = ⊤`, so
`total` is immediate. `sound` (`Spec.decode_sound`) is again
`Spec.resAtMost_transfer`, along `Fin.val`. The decoder is a plain computable
`def`; it filters `Finset.univ` over `Fin S.card × Letter × Fin S.card` and maps
the result to `ℕ × Letter × ℕ`.

The decoded threshold is the number of marked elements, which may be larger
than the number of facts. That is harmless: `Problem.IsYes` places no bound on
`k`.

## Summary of choices

1. One binary relation per letter, indexed by `Problem.Letter`, rather than a
   separate sort of fact elements: this is the set semantics of the paper.
2. Threshold in unary as the cardinality of a marked set, after capping `k` at
   `|D|`. The answer is unchanged, and the cap is at most the size.
3. The marked set is unconstrained: any set of elements, of any kind, whose
   cardinality is read.
4. Universe = active domain plus `Problem.size I` isolated filler elements.
   The fillers make the universe linear in the declared size, which accounts
   for binary node identifiers and a binary `k`. The marked set sits on the
   fillers.
5. `wfSentence = ⊤`: every finite structure represents an instance, and the
   decoder never fails.
