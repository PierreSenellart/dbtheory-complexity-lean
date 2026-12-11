# Notes on `Spec.lean`

`Spec.lean` states Theorem 6.1 ("Let `L` be a reduced finite language that contains a word
with a repeated letter. Then `RES_set(L)` is NP-complete") with the DescriptiveComplexity
library, one problem on finite structures for each parameter `q : Problem.Param` (an alphabet
`Σ` and a language `L ⊆ Σ*` satisfying the hypotheses of the theorem).

## Vocabulary `Spec.L q`

The relation symbols are the constructors of `Spec.Rel q`:

| Symbol | Arity | Meaning |
|---|---|---|
| `edge a`, one per letter `a ∈ Σ` (indexed by `{a // a ∈ q.alphabet}`) | 2 | `edge a x y`: the fact `x -a-> y` |
| `other` | 2 | `other x y`: some fact from `x` to `y` has a label outside `Σ` |
| `budget` | 1 | the marked set whose cardinality is the threshold `k` |

There are no function symbols, so the vocabulary is relational. It is finite (`|Σ| + 2`
symbols) and depends on `q` only through `Σ`. The abbreviations `edgeRel`, `otherRel`,
`budgetRel` give the symbols with the type `(L q).Relations n`.

**Why one relation per letter.** A fact `v -a-> v'` with `a ∈ Σ` is the tuple `(v, v')` of
`edge a`. Facts are a set (set semantics), and so are relations, so the facts of the
database with labels in `Σ` correspond one-to-one to the tuples of the `edge` relations.

**Why `other`.** `Problem.Instance` does not restrict the labels. `Problem.IsYes` makes an
instance with a label outside `Σ` a no-instance. Such a label cannot be given its own `edge`
relation, since the vocabulary is fixed and finite, so these facts are kept as the pairs of a
single relation `other`. The problem only asks whether `other` is empty, so it does not matter
that different outside labels on the same pair become one pair of `other`.

## The problem `Spec.problem q`

`Spec.ResHolds q A`, for a structure `A`, holds when:

1. `A` is finite;
2. `other` is empty (`¬ HasOther q A`);
3. some set `R ⊆ SFacts q A` of facts satisfies `¬ SSatisfies (SFacts q A \ R) q.lang` and
   `R.ncard ≤ (Budget q A).ncard`.

Here `SFacts q A` is the set of triples `(a, x, y)` with `a ∈ Σ` and `edge a x y`. These are
the facts of the structure, written as label, tail, head. `SWalkFrom` and `SSatisfies` copy
`Problem.WalkFrom` and `Problem.Satisfies` on such sets of triples: an `L`-walk is a sequence
of consecutive facts whose labels spell a word of `L`. Item 3 says that `R` is a contingency
set with at most as many facts as the `budget` set has elements, i.e. resilience `≤ k`.
Isomorphism invariance is proved by transporting facts, walks and cardinalities along the
isomorphism.

## The encoding `Spec.encoding q`

For an instance `I = (D, k)`:

* **Universe** (`Spec.Univ I`): `{v // v ∈ nodes D} ⊕ Fin (Problem.size I)`. The first part
  is the nodes of the database, the numbers that occur as a tail or a head of a fact
  (`Spec.nodes`). The second part has one element for each bit of the binary input as counted
  by `Problem.size`.
* **`edge a`** holds on `(inl u, inl v)` iff `(u, a, v) ∈ D`.
* **`other`** holds on `(inl u, inl v)` iff `D` has a fact from `u` to `v` whose label is not
  in `Σ`.
* **`budget`** holds on `inr p` iff `p < min k |D|` (`Spec.cap I`). The threshold is
  written in unary, as the size of a marked set, after capping.
* The elements of the second part are not in any `edge` or `other` tuple.

The encoder `Spec.encRel` is a plain computable `def` that decides each relation with
`decide`, using `Finset` membership and bounded existentials over `D`.

### Choices

* **Node names.** The structure keeps nodes only up to isomorphism. The node names (natural
  numbers) do not matter for the question, which depends only on how the facts are arranged.
* **The second part of the universe.** `Problem.size` counts the binary lengths of every node
  name, label and of `k`. Nodes, facts and the capped threshold alone can be far fewer than
  `Problem.size I` (large node names or a large `k` take many bits). This would break the
  `le_card` bound ("no compression") of `Encoding`. The `Problem.size I` extra elements, one
  per input bit, make the universe size `|nodes D| + size I`, which lies between `size I` and
  `3 · size I` (`|nodes D| ≤ 2|D| ≤ 2 · size I`). So both bounds are linear (`c = 3`, `d = 1`
  for `card_le`, `c = 1`, `d = 1` for `le_card`). The library's binary subset-sum encoding
  also has one element per bit position. These elements also carry the marked set.
* **Capping the threshold.** Writing `k` in unary would break `card_le`, since `k` can be
  exponential in its bit length. The encoder writes `min k |D|` instead. This does not change
  the answer, because every contingency set is a subset of `D` and so has at most `|D|`
  facts: "some contingency set has `≤ k` facts" iff "some contingency set has
  `≤ min k |D|` facts". The capped value is at most `|D| ≤ size I`, so it fits in the second
  part of the universe.
* **Facts with labels outside `Σ`.** These are encoded through `other` (see above), so the
  encoding stays faithful on every instance, including those that `IsYes` rejects for their
  labels.

`Spec.encoding_size` is `rfl`: the declared size is `Problem.size`.

## Well-formedness `Spec.wfSentence q`

The well-formedness sentence is `⊤`, so `Spec.wellFormed q` holds on every structure. The
decoder below reads every finite structure as an instance with the same answer, so no
structure needs to be excluded. Some structures are not in the image of the encoder: the
number of elements outside the nodes may differ from the bit size, `budget` may mark nodes,
and nodes may be isolated. These structures are still readable as instances. Isolated
elements become nodes that occur in no fact, so they do not appear in the decoded database.
The answer depends only on the facts, on whether `other` is empty, and on the number of
`budget` elements.

`MainStatement` is therefore NP-completeness of `⊤ ⊓ problem q`, i.e. of `problem q` on all
finite structures, for every `q`.

## Faithfulness `Spec.faithful q`

`Problem.IsYes q I ↔ (wellFormed q ⊓ problem q) (Univ I)` is proved in full. The core is
`Spec.exists_contingency_iff`. It says that contingency sets of a database `D` with at most
`k` facts correspond to contingency sets of a structure with at most `k` facts. The
hypotheses are an injective naming `ν` of the structure's elements by numbers under which the
structure's facts are exactly the facts of `D`, and every fact of `D` has named endpoints.
For the encoding, `ν` names a node by itself and the extra element `p` by
`1 + max(nodes) + p`. The labels-in-`Σ` conjunct of `IsYes` matches the emptiness of
`other`. Faithfulness uses the fact that `[] ∉ L` (`Spec.nil_not_mem_lang`). This follows
from the parameter's hypotheses: the empty word is a strict infix of the word with a repeated
letter. Without it, the empty word would label a walk in every database but not in an empty
structure.

## Decoding `Spec.decoding q`

The decoder `Spec.decode q` is a computable function that never returns `none`. For a
presented structure on `Fin n`, it returns the instance with:

* database `Spec.decodeDb q S`: the fact `(x, a, y)` (node names `x, y < n`) for every tuple
  `edge a x y`, and the fact `(x, fresh q, y)` for every pair `other x y`. Here
  `Spec.fresh q = max Σ + 1` is a letter outside `Σ`;
* threshold `Spec.decodeK q S`: the number of `budget` elements.

`sound` uses `Spec.exists_contingency_iff` again, with `ν = Fin.val`. The decoded facts carry
a label outside `Σ` exactly when `other` is nonempty. `total` holds by `rfl`.

## Statement

```lean
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Complete (Spec.wellFormed q ⊓ Spec.problem q)
```

It is stated and neither proved nor assumed. All other declarations are proved without `sorry`
and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
