# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15(2), first sentence, of ten Cate, Kolaitis and Lutz,
*Query Repairs* (ICDT 2025): "⪯^edit-dist-repair-existence is coNExpTime-complete". In the
full version this is Theorem 5.17(1). The statement is

```lean
def MainStatement : Prop :=
  DescriptiveComplexity.coNEXPTIME.Complete (Spec.wellFormed ⊓ Spec.problem)
```

`MainStatement` is neither proved nor assumed. Everything else is proved, with no `sorry`
and only the standard axioms. `scripts/check.sh` prints `CHECK PASSED`.

## Overview

| Declaration | Role |
|---|---|
| `Spec.L` | the relational vocabulary (declared with `fo_language`, symbols `rp…`) |
| `Spec.Represents A i` | the structure `A` describes the instance `i` |
| `Spec.problem` | `A` describes some yes-instance |
| `Spec.WF`, `Spec.wfSentence`, `Spec.wellFormed` | well-formedness, as a proposition and as an FO sentence (`realize_wfSentence` says they agree) |
| `Spec.Univ`, `Spec.encRelBool`, `Spec.encoding` | the encoder: universe, relations (`Bool`-valued), size bounds |
| `Spec.encoding_size` | `encoding.size = Problem.size` (by `rfl`) |
| `Spec.faithful` | `IsYes i ↔ (wellFormed ⊓ problem) (encoding.Univ i)` |
| `Spec.decode`, `Spec.decoding` | the computable decoder and the bundled `Decoding` |
| `Spec.isYes_ren_iff`, `Spec.isYes_of_setEq` | `Problem.IsYes` is invariant under renaming all numbers and under reordering or duplicating atoms and examples |

## The vocabulary

| Symbol | Arity | Meaning |
|---|---|---|
| `isHead h` | 1 | `h` is the head element. Its entries are the answer variables of the query. |
| `isQAtom a` | 1 | `a` is an atom of the body of the query. |
| `isPos e` / `isNeg e` | 1 | `e` is a positive / negative example. Its entries are its tuple. |
| `isIdx k` | 1 | `k` is a position. |
| `lt k k'` | 2 | position `k` comes before position `k'`. |
| `fact e a` | 2 | the atom `a` is a fact of the example `e`. |
| `rel a r` | 2 | the relation symbol of the atom `a` is `r`. |
| `entry l k x` | 3 | the entry at position `k` of the list carried by `l` is `x`. |

Three kinds of elements carry a list of numbers: the head element (answer variables), an
atom (its arguments) and an example (its tuple). In each case the list is read through
`entry`. The `r`-th entry sits at the position of rank `r`, where the rank of a position is
the number of positions before it in `lt`.

## The encoding (`Spec.encoding`)

For an instance `i`, the universe `Univ i` is the disjoint sum of five parts:

1. **Numbers.** One element per distinct number of `i` (`nameSet i`). Relation symbols,
   query variables and example values all share this one pool. `Problem.lean` gives them
   all type `ℕ`, so the same number used in two roles is one element.
2. **Atoms.** One element per distinct pair *(owner, atom)* (`atomSet i`). The owner is
   `none` for the body of the query and `some (polarity, example)` for a fact. So a query
   atom and an identical fact are different elements, and so are identical facts in
   different examples.
3. **Examples.** One element per distinct pair *(polarity, example)* (`exSet i`).
4. **Positions.** `Problem.size i` positions `0 … size i − 1`, ordered by `lt`.
5. **The head element.**

Relations (`encRelBool`):

- `isHead` holds on the head element.
- `isQAtom` holds on atoms owned by the query.
- `isPos` / `isNeg` hold on examples of polarity `true` / `false`.
- `isIdx` holds on positions, and `lt r r'` holds iff `r < r'`.
- `fact e a` holds iff `a` is owned by `e`.
- `rel a n` holds iff `n` is the relation symbol of `a`.
- `entry l r n` holds iff the list carried by `l` has `n` at index `r`.

All of these are plain computations (Finset membership, list indexing), so the encoder is a
computable `def`. `#guard`s at the end of `Spec.lean` run it on a small instance.

### Choices made in the encoding

- **Numbers are kept only up to identity.** All numbers in the problem are names: of
  relation symbols, of variables, of values. Nothing compares them except for equality.
  So the structure has one bare element per distinct number, and the actual value is
  dropped. This is justified by `isYes_ren_iff`: applying a permutation of `ℕ` to every
  number of an instance (relation symbols, query variables, values) does not change
  `Problem.IsYes`. That theorem covers fitting, homomorphisms, cores, edit distance, the
  candidate query language and well-formedness.
- **No unary or binary encoding of the numbers themselves.** The instance has no numeric
  quantity: there is no distance bound in the input, and edit distances are computed, not
  given. A unary encoding of a *name* `n` would need `n` elements, while `Problem.size`
  counts only `⌊log₂ n⌋ + 1` bits for it, which breaks `card_le`. Capping is not possible
  either, because capping merges distinct names. The only numbers that are actually
  encoded are list indices and list lengths, and those are in unary: the index of an
  entry is the size of the marked set of positions before its position, and a list's
  length is the number of positions it uses. The capping allowance in the task is not used.
- **`size i` positions.** Because names are bare elements, the structure has nothing that
  reflects their bit length, while `Problem.size` counts it. To keep the declared size and
  the universe polynomially related in both directions, the position sort has exactly
  `Problem.size i` elements. Every list of `i` is at most that long
  (`head_length_le`, `args_length_le_of_body`, `args_length_le_of_fact`,
  `tuple_length_le`), so all lists fit. The positions past the longest list carry no
  entry. With this choice:
  - `card_le`: `|Univ i| ≤ 5 · (size i + 1)`. There are at most `size i` numbers, atoms
    and examples each, because every occurrence contributes at least one bit and every
    atom and example at least one to `size`.
  - `le_card`: `size i ≤ |Univ i|`.
- **Atoms and examples are sets.** The order and multiplicity of the atoms of the query,
  of the facts of an example, and of the examples in `pos` and `neg` are not kept: equal
  entries become one element. This is justified by `isYes_of_setEq`: `Problem.IsYes` only
  looks at these lists through membership (`CQ.canon` uses `toFinset`, and fitting and
  `HasSymbol` use `∈`). The head, the arguments of an atom and the tuple of an example are
  lists, and they are encoded with their order and repetitions.
- **The input conventions are not part of well-formedness.** Consistent arities, a safe
  query with repetition-free answer variables, and examples of the right arity are part
  of `Problem.IsYes` (see `Problem.NOTES.md`, point 3). An input that violates them is
  still an instance, and a no-instance. So the structure side encodes such inputs too, and
  `wellFormed` does not exclude them.

## The problem on structures (`Spec.problem`)

`Represents A i` holds when there is a naming `ν : ℕ → A`, injective on the numbers of
`i`, such that:

- there is a head element, and every head element carries `i.query.head`;
- the query atoms are exactly the atoms of `i.query.body`;
- the positive (negative) examples are exactly the data examples of `i.pos` (`i.neg`).

An element *is* an atom `α` when its unique `rel`-target is `ν α.rel` and it carries
`α.args`. It *is* a data example when it carries the tuple and its facts are exactly the
atoms of the example. "Carries `xs`" (`ListAt`) means that the entries of the element are
exactly the `ν xs[r]` at positions of rank `r`, and that every rank below the length is the
rank of some position. Elements in no such role are not looked at.

`problem A` is `∃ i, Represents A i ∧ IsYes i`. Two lemmas make this the intended problem:

- `isYes_of_represents`: two instances described by the same structure have the same
  answer. The two namings give a correspondence of numbers, which extends to a
  permutation of `ℕ` (`exists_perm_extend`). That reduces the claim to
  `isYes_ren_iff` and `isYes_of_setEq`.
- `problem_iff_of_represents`: on a structure that describes `i`, `problem` is
  `IsYes i`.

Isomorphism invariance is `represents_iso`. A structure that describes no instance is a
no-instance. This matters only for structures that are not well-formed, because every
well-formed structure describes the instance it decodes to.

Defining `problem` through `Represents`, rather than restating cores and edit distance on
structures, keeps the semantics literally the one of `Problem.lean`. The only bridge is
the description relation, and the lemmas above establish it.

## Well-formedness (`Spec.wfSentence`)

`WF` is a conjunction of ten first-order conditions. `realize_wfSentence` proves that the
sentence written with the library's `fo%` syntax expresses exactly `WF`.

1. There is exactly one head element.
2. `lt` is irreflexive.
3. `lt` is transitive.
4. `lt` is total on positions.
5. Entries sit at positions.
6. `entry` is functional: one entry per element and position.
7. Entries occupy an initial segment: if `l` has an entry at `k`, it has one at every
   position before `k`.
8. `rel` is functional.
9. Every query atom has a relation symbol.
10. Every fact has a relation symbol.

These are exactly what decoding needs. The following are deliberately not required:

- disjointness of the sorts, e.g. an element that is both an atom and a number;
- the absence of isolated or unused elements;
- unused positions, or entries on elements that carry no list.

Such junk is invisible to `Represents`, so excluding it would add conditions without
changing the problem on well-formed structures. Irreflexivity and transitivity of `lt` are
stated for all elements, which the encoding satisfies, and totality only on positions.

## The decoding (`Spec.decoding`)

`decode S` returns `none` when the presented structure fails `WF`, which is checked by a
decidable instance. Otherwise it returns `instF S`:

- **Names.** The number naming an element is its index in `Fin S.card`.
- **Lists.** The list carried by `l` has length "the number of positions holding an entry
  of `l`". Its `r`-th entry is read at the position of rank `r`, with ranks computed by
  counting.
- **Atoms.** The relation symbol of an atom is its `rel`-target.
- **Query and examples.** The head comes from the head element. The body consists of the
  `isQAtom` elements. The examples are the `isPos` / `isNeg` elements, each with the
  atoms it has `fact` to.

Correctness is `represents_instF`: a well-formed structure describes its decoded instance.
The order lemmas behind it are `rankF_lt`, `rankF_inj`, `mem_iff_rankF_lt` and
`exists_rankF`. They say that ranks of positions are distinct, and that the positions
holding entries of an element are exactly those of rank below their count. Soundness then
follows from `problem_iff_of_represents`, and totality from `realize_wfSentence`. The
decoder is a computable `def`, and a `#guard` runs it on a hand-written five-element
presentation.

## Faithfulness (`Spec.faithful`)

The encoded structure of every instance describes that instance (`represents_enc`) and is
well-formed (`wf_enc`). So `IsYes i ↔ (wellFormed ⊓ problem) (encoding.Univ i)` follows
from `problem_iff_of_represents`. The structure on `encoding.Univ i` is the library's
`Encoding.str`, which is definitionally the `univStr` instance on `Univ i` used in these
proofs.
